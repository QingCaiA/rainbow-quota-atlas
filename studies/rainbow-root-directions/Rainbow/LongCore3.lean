import Rainbow.LongCore0

/- Ledger.lean -/
section
/- Arbitrary sets of allowed widths. The one-row induction is adapted from
   QingCaiA, rainbow-long-chains, Sums.lean (MIT). -/
open Finset
namespace Rainbow.Cascade
open Cuts Nested Long
variable {k x u v s t m N C r : ℕ} {w : ℕ → ℕ}

inductive Ledger {k : ℕ} (w : ℕ → ℕ) (u v s : ℕ) : ℕ → ℕ → Money k → Prop
  | base {f} (p : Base v s u f) : Ledger w u v s u 0 f
  | step {a t x f} (old : Ledger w u v s a x f) (le : t ≤ a) (ok : ∃ i, t = w i)
      (i j : Fin k) : Ledger w u v s t (x+1) (fun l =>
        f l + (if l=i then t else 0) + (if l=j then u+x-t else 0))

def Serve (w : ℕ → ℕ) (u v s t x : ℕ) (P : Pool k) (C : ℕ) : Prop :=
  ∀ e : Money k, (∑ i, e i) = seed u v s + bill u x + C →
    ∃ f g, Ledger w u v s t x f ∧ P g ∧ ∀ i, e i = f i + g i

lemma rows {P : Pool k} {a : ℕ}
    (h : Serve w u v s a x (withPackets P m t) (C+m*t))
    (le : t ≤ a) (ok : ∃ i, t = w i) (tu : t ≤ u)
    (pay : ∀ y ≥ x, k*(u+y-t)+(y+1)*t < seed u v s + bill u (y+1) + C + (x+m)*t) :
    Serve w u v s t (x+m) P C ∨ (m = 0 ∧ Serve w u v s a x P C) := by
  induction m generalizing P C with
  | zero =>
    right
    refine ⟨rfl,?_⟩
    intro e he
    obtain ⟨f,g,p,⟨z,b,hz,⟨w,ws,hw⟩,out⟩,eq⟩ := h e (by simpa using he)
    refine ⟨f,z,p,hz,fun i => ?_⟩
    have wi : w i = 0 := Nat.eq_zero_of_le_zero
      ((single_le_sum (f:=w) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans ws.le)
    simpa [out,hw,wi] using eq i
  | succ m ih =>
    let Q := withPackets P 1 t
    have hh : Serve w u v s a x (withPackets Q m t) (C+t+m*t) := by
      intro e he
      obtain ⟨f,g,p,⟨z,b,hz,⟨w,ws,hw⟩,out⟩,eq⟩ := h e (by rw [Nat.succ_mul]; omega)
      obtain ⟨i,hi⟩ := afford (e:=w) (d:=0) (by rw [mul_zero,ws]; omega)
      have fit : 1 ≤ w i := hi
      refine ⟨f,g,p,⟨fun l => z l + if l=i then t else 0,fun l => spend w i 1 l*t,
        ⟨z,_,hz,⟨fun l => if l=i then 1 else 0,by simp,fun _ => rfl⟩,fun l => by
          by_cases d : l=i <;> simp [d]⟩,⟨spend w i 1,by have := spent fit;omega,fun _ => rfl⟩,?_⟩,eq⟩
      intro l
      rw [out,hw]
      have q := Nat.mul_le_mul_right t (refund fit l).le
      have q' := Nat.mul_le_mul_right t (refund fit l).ge
      rw [add_mul] at q q'
      by_cases d : l=i <;> simp only [d,if_true,if_false,one_mul,zero_mul] at q q' ⊢ <;> omega
    have aux : ∃ b, t ≤ b ∧ Serve w u v s b (x+m) Q (C+t) := by
      rcases ih hh (fun y hy => by have a1 := pay y hy;rw [← add_assoc x,Nat.succ_mul (x+m)] at a1;omega) with r | ⟨rfl,r⟩
      · exact ⟨_,le_rfl,r⟩
      · exact ⟨_,le,r⟩
    obtain ⟨b,bt,s⟩ := aux
    left
    intro e he
    obtain ⟨j,hj⟩ := afford (e:=e) (d:=u+(x+m)-t) (by have a1 := pay (x+m) (by omega);rw [← add_assoc x] at he a1;omega)
    have fit : u+(x+m)-t ≤ e j := by omega
    obtain ⟨f,g,p,⟨z,b',hz,⟨w,ws,hw⟩,out⟩,eq⟩ :=
      s (spend e j (u+(x+m)-t)) (by rw [← add_assoc x,bill_next] at he; have := spent fit;omega)
    obtain ⟨i,hi⟩ := afford (e:=w) (d:=0) (by rw [mul_zero,ws]; omega)
    have one : 1 ≤ w i := hi
    refine ⟨_,z,p.step bt ok i j,hz,fun l => ?_⟩
    have wi : spend w i 1 l = 0 := Nat.eq_zero_of_le_zero
      ((single_le_sum (f:=spend w i 1) (fun _ _ => Nat.zero_le _) (mem_univ l)).trans
        (by have := spent one; omega))
    have r := refund fit l
    rw [eq,out,hw] at r
    have ew := refund one l
    rw [wi,zero_add] at ew
    rw [← ew] at r
    by_cases d : l=i <;> simp only [d,if_true,if_false,one_mul,zero_mul] at r ⊢ <;> omega

lemma batch {P : Pool k} {a : ℕ} (pos : 0 < N)
    (h : Serve w u v s a x (withPackets P N t) (C+N*t))
    (le : t ≤ a) (ok : ∃ i, t = w i) (tu : t ≤ u)
    (pay : ∀ y ≥ x, k*(u+y-t)+(y+1)*t < seed u v s + bill u (y+1) + C + (x+N)*t) :
    Serve w u v s t (x+N) P C :=
  (rows h le ok tu pay).resolve_right fun q => (ne_of_gt pos) q.1


lemma openBank {P : Pool k} (hk : 1 ≤ k) (vu : v ≤ u) (hz : k*k ≤ C) (p0 : k*u ≤ C) (h : ready P C) :
    Serve w u v s u 0 P C := by
  induction u, vu using Nat.le_induction with
  | base =>
    intro e he
    obtain ⟨f,g,p,r,eq⟩ := stars (n:=v-s) h (.inl hz) e (by simpa [seed,bill,edges] using he)
    exact ⟨f,g,.base (.ground p),r,eq⟩
  | succ u le ih =>
    have ih := ih (show k*u ≤ C from (Nat.mul_le_mul_left k (Nat.le_succ _)).trans p0)
    intro e he
    have next : seed (u+1) v s = seed u v s + u := by
      unfold seed
      rw [Nat.succ_sub le,bill_next,Nat.add_sub_of_le le,add_assoc]
    have b0 (a) : bill a 0 = 0 := by simp [bill,edges]
    have pay : k*u < ∑ i, e i := by
      rw [next,b0] at he
      rw [Nat.mul_succ] at p0
      omega
    obtain ⟨i,hi⟩ := afford pay
    have fit : u ≤ e i := by omega
    obtain ⟨f,g,p,r,eq⟩ := ih (spend e i u) (by rw [b0];rw [b0,next] at he;have := spent fit;omega)
    have base : Base v s u f := by cases p with | base p => exact p
    refine ⟨_,g,.base (base.grow i),r,?_⟩
    intro l
    have ex := refund fit l
    rw [eq] at ex
    omega

end Rainbow.Cascade
end

/- Initial.lean -/
section
/- From Rainbow/Mark.lean -/
section
open Finset
namespace Rainbow.Nested
open Cuts
variable {V C : Type*} [DecidableEq V] {c : V → V → C}
  {S Y D : Finset V} {x y z : V} {j : C} {p : V → C}

/-- Every rainbow triangle consumes the mark of each non-hub vertex.
Each pair of hub vertices in it consumes the same global colour. -/
structure Mark (c : V → V → C) (S Y : Finset V) (j : C) (p : V → C) : Prop where
  out : ∀ x ∈ S, x ∉ Y → ∀ y z, Blade c S x (y,z) → c x y = p x ∨ c x z = p x
  hub : ∀ x ∈ Y, ∀ y ∈ Y, ∀ z, Blade c S x (y,z) → c x y = j
  sub : Y ⊆ S

omit [DecidableEq V] in
lemma flip (sym : ∀ x y, c x y = c y x) (b : Blade c S x (y,z)) :
    Blade c S x (z,y) :=
  ⟨b.right,b.left,b.vr,b.vl,b.lr.symm,b.spokes.symm,
    by change c x z ≠ c z y; rw [sym z y];exact b.second,
    by change c x y ≠ c z y; rw [sym z y];exact b.first⟩

noncomputable def extend (c : V → V → C) (x : V) (l : V → C) (y z : V) :=
  if y = x then l z else if z = x then l y else c y z

lemma esym (sym : ∀ x y, c x y = c y x) (x : V) (l : V → C) :
    ∀ y z, extend c x l y z = extend c x l z y := by
  intro y z
  by_cases a : y=x <;> by_cases b : z=x <;> simp [extend,a,b,sym y z]

lemma keep {l : V → C} {a : V} (fresh : x ∉ S)
    (u : a ∈ S) (v : y ∈ S) (w : z ∈ S) (b : Blade (extend c x l) (insert x S) a (y,z)) :
    Blade c S a (y,z) := by
  have ax : a ≠ x := fun e => fresh (e ▸ u)
  have yx : y ≠ x := fun e => fresh (e ▸ v)
  have zx : z ≠ x := fun e => fresh (e ▸ w)
  exact ⟨v,w,b.vl,b.vr,b.lr,by simpa [extend,ax,yx,zx] using b.spokes,
    by simpa [extend,ax,yx,zx] using b.first,by simpa [extend,ax,yx,zx] using b.second⟩

variable [DecidableEq C]

lemma mass_step (c : V → V → C) (fresh : x ∉ S) (ds : D ⊆ S) (i a k : C) :
    mass (extend c x (fun y => if y ∈ D then i else a)) (insert x S) {k} =
    mass c S {k} + 2*((if k=i then D.card else 0)+(if k=a then S.card-D.card else 0)) := by
  let l := fun y => if y ∈ D then i else a
  let f := extend c x l
  let q := fun u v => if u ≠ v ∧ f u v = k then 1 else (0:ℕ)
  have row : (∑ y ∈ S, q x y) =
      (if k=i then D.card else 0)+(if k=a then S.card-D.card else 0) := by
    have tot : (∑ y ∈ S, q x y) = (∑ y ∈ D, q x y) + ∑ y ∈ S \ D, q x y := by
      rw [add_comm,sum_sdiff ds]
    have l1 : (∑ y ∈ D, q x y) = if k=i then D.card else 0 := by
      have e (y) (hy : y ∈ D) : q x y = if k=i then 1 else 0 := by
        have n : x ≠ y := fun e => fresh (e.symm ▸ ds hy)
        simp [q,f,l,extend,hy,n,eq_comm]
      rw [sum_congr rfl e,sum_const,smul_eq_mul]
      split <;> simp
    have l2 : (∑ y ∈ S \ D, q x y) = if k=a then S.card-D.card else 0 := by
      have e (y) (hy : y ∈ S \ D) : q x y = if k=a then 1 else 0 := by
        have n : x ≠ y := fun e => fresh (e.symm ▸ (mem_sdiff.mp hy).1)
        simp [q,f,l,extend,(mem_sdiff.mp hy).2,n,eq_comm]
      rw [sum_congr rfl e,sum_const,smul_eq_mul,card_sdiff ds]
      split <;> simp
    rw [tot,l1,l2]
  have col : (∑ y ∈ S, q y x) = ∑ y ∈ S, q x y := by
    apply sum_congr rfl
    intro y hy
    have n : y ≠ x := fun e => fresh (e ▸ hy)
    simp [q,f,extend,n,n.symm]
  have inner : (∑ y ∈ S, ∑ z ∈ S, q y z) = mass c S {k} := by
    simp only [mass,pairs,card_filter,sum_product,mem_singleton]
    refine sum_congr rfl (fun y hy => sum_congr rfl (fun z hz => ?_))
    simp [q,f,extend,show y ≠ x from fun e => fresh (e ▸ hy),show z ≠ x from fun e => fresh (e ▸ hz)]
  change mass f (insert x S) {k} = _
  have all : mass f (insert x S) {k} = ∑ y ∈ insert x S, ∑ z ∈ insert x S, q y z := by
    simp only [mass,pairs,card_filter,sum_product,mem_singleton,q]
  rw [all,sum_insert fresh]
  simp_rw [sum_insert fresh]
  rw [sum_add_distrib,col,inner,row,show q x x = 0 by simp [q]]
  omega
end Rainbow.Nested

end

/- From Rainbow/Paint.lean -/
section
open Finset
namespace Rainbow.Nested
open Cuts
variable {V : Type*} [DecidableEq V] {k u v x t : ℕ}

noncomputable def toll (u v : ℕ) := edges v + v*(u-v)
def State (S : Finset V) (u v t : ℕ) (j : Fin k) (f : Money k) : Prop :=
  ∃ (c : V → V → Fin k) (Y : Finset V) (p : V → Fin k),
    (∀ x y, c x y = c y x) ∧
    (∀ i, mass c S {i} = 2*(f i + if i=j then toll u v else 0)) ∧
    Mark c S Y j p ∧ Y.card = u ∧
    ∀ d ≤ t, d ≤ v ∨ d=u → ∃ D ⊆ Y, D.card = d ∧
      (d ≤ v → ∀ y ∈ D, ∀ z ∈ Y, c y z = j) ∧
      ∀ y ∈ S, y ∉ Y → ∀ z ∈ D, c y z = p y

lemma initial (j : Fin k) (vu : v ≤ u) {f : Money k} (pl : Plan (u-v) f)
    (S : Finset V) (hu : S.card = u) : State S u v u j f := by
  obtain ⟨D,ds,dv⟩ := exists_subset_card_eq (show v ≤ S.card by omega)
  let Z := S \ D
  have cz : Z.card = u-v := by rw [show Z = _ from rfl,card_sdiff ds,hu,dv]
  obtain ⟨g,sym,m,free⟩ := Realization.on_set (show 1 ≤ k from by have := j.isLt;omega) pl Z cz
  let c := Realization.glue D (fun _ _ => j) g j
  have sc : ∀ a b, c a b = c b a := Realization.glue_sym (fun _ _ => rfl : ∀ x y : V, j=j) sym D j
  have fixed (a) (ha : a ∈ D) (b) : c a b = j := by simp [c,Realization.glue,ha]
  have rest (a) (ha : a ∉ D) (b) (hb : b ∉ D) : c a b = g a b := by
    simp [c,Realization.glue,ha,hb]
  refine ⟨c,S,fun _ => j,sc,?_,⟨fun _ h n => (n h).elim,?_,Subset.rfl⟩,hu,?_⟩
  · intro i
    have h := Realization.glue_mass (show Disjoint D Z from disjoint_sdiff)
      (fun _ _ => j) g j i
    rw [show D ∪ Z = S from union_sdiff_of_subset ds,m,dv,cz] at h
    have mono : mass (fun _ _ : V => j) D {i} = 2*(if i=j then edges v else 0) := by
      by_cases e : i=j
      · subst i
        have e : pairs (fun _ _ => j) D {j} = D.offDiag := by ext ⟨a,b⟩; simp [mem_offDiag]
        rw [mass,e,offDiag_card,dv,if_pos rfl]
        have := twice v
        omega
      have e' : pairs (fun _ _ => j) D {i} = ∅ := by ext ⟨a,b⟩; simp [Ne.symm e]
      rw [mass,e',card_empty,if_neg e]
    change mass c S {i} = _ at h
    rw [mono] at h
    rw [h,toll]
    split <;> omega
  · intro a ha b hb z blade
    by_cases ad : a ∈ D
    · exact fixed a ad b
    by_cases bd : b ∈ D
    · rw [sc]; exact fixed b bd a
    by_cases zd : z ∈ D
    · exact (blade.second (show c a z = c b z by rw [sc a z,sc b z,fixed z zd,fixed z zd])).elim
    apply False.elim
    apply free 3 le_rfl
    have ab := rest a ad b bd
    have az := rest a ad z zd
    have bz := rest b bd z zd
    let f := fun i : ℕ => if i = 1 then b else if i = 2 then z else a
    have ab' : a ≠ b := blade.vl
    have az' : a ≠ z := blade.vr
    have bz' : b ≠ z := blade.lr
    have eq₁ : g a b ≠ g a z := by rw [← ab,← az];exact blade.spokes
    have eq₂ : g a b ≠ g b z := by rw [← ab,← bz];exact blade.first
    have eq₃ : g a z ≠ g b z := by rw [← az,← bz];exact blade.second
    refine ⟨f,rfl,?_,?_,?_⟩
    · intro i hi j hj
      have := mem_range.mp hi
      have := mem_range.mp hj
      have : i=0 ∨ i=1 ∨ i=2 := by omega
      have h' : j=0 ∨ j=1 ∨ j=2 := by omega
      rcases this with rfl|rfl|rfl <;> rcases h' with rfl|rfl|rfl <;>
        simp [f,ab',az',bz',ab'.symm,az'.symm,bz'.symm]
    · intro i hi j hj
      have := mem_range.mp hi
      have := mem_range.mp hj
      have : i=0 ∨ i=1 ∨ i=2 := by omega
      have h' : j=0 ∨ j=1 ∨ j=2 := by omega
      rcases this with rfl|rfl|rfl <;> rcases h' with rfl|rfl|rfl <;>
        simp [f,sym z a,eq₁,eq₂,eq₃,eq₁.symm,eq₂.symm,eq₃.symm]
    intro i hi
    have : i=0 ∨ i=1 ∨ i=2 := by omega
    have h : z ∈ S := blade.right
    rcases this with rfl|rfl|rfl <;> simp [f,Z,ha,hb,h,ad,bd,zd]
  intro d _ ok
  by_cases h : d ≤ v
  · obtain ⟨T,td,ct⟩ := exists_subset_card_eq (show d ≤ D.card by omega)
    exact ⟨T,td.trans ds,ct,fun _ y hy z _ => fixed y (td hy) z,fun _ hy n => (n hy).elim⟩
  exact ⟨S,Subset.rfl,hu.trans (ok.resolve_left h).symm,fun a => (h a).elim,fun _ hy n => (n hy).elim⟩

end Rainbow.Nested

end
end

/- Indices.lean -/
section
open Finset
namespace Rainbow.Cascade
open Nested Long
variable {V C : Type*} [DecidableEq V] {k u v s t x : ℕ} {S : Finset V}
  {w : ℕ → ℕ} {a : V → ℕ} {j : C} {q : V → C}

noncomputable def front (S : Finset V) (a : V → ℕ) (t : ℕ) := S.filter fun y => a y < t

omit [DecidableEq V] in
lemma front_le {l : ℕ} (lt : l ≤ t) : front S a l ⊆ front S a t :=
  fun _ e => mem_filter.mpr ⟨(mem_filter.mp e).1,(mem_filter.mp e).2.trans_le lt⟩

lemma indexSet (S : Finset V) : ∃ a : V → ℕ, (∀ y ∈ S, a y < S.card) ∧
    ∀ t ≤ S.card, (front S a t).card = t := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => 0,by simp,fun t h => by simp [front] at *;omega⟩
  | @insert y T hy ih =>
    obtain ⟨a,small,count⟩ := ih
    let b := fun z => if z=y then T.card else a z
    rw [card_insert_of_not_mem hy]
    have h (z) (hz : z ∈ T) : b z = a z := if_neg (show z ≠ y from fun e => hy (e ▸ hz))
    have all (z) (hz : z ∈ insert y T) : b z < T.card+1 := by
      rcases mem_insert.mp hz with rfl|m
      · simp [b]
      rw [h z m]
      exact Nat.lt_succ_of_lt (small z m)
    refine ⟨b,all,?_⟩
    intro t ht
    by_cases e : t = T.card+1
    · subst t
      rw [front,filter_true_of_mem all,card_insert_of_not_mem hy]
    have eq : front (insert y T) b t = front T a t := by
      ext z
      by_cases zy : z=y
      · subst z
        simp [front,b,hy,show ¬ T.card < t by omega]
      simp [front,b,zy]
    rw [eq,count t (by omega)]

/-- A colour restriction is imposed only across a permitted cut, or
    between two vertices of the innermost block. -/
def Across (w : ℕ → ℕ) (v : ℕ) (a : V → ℕ) (j : C) (q : V → C) (y z : V) (i : C) :=
  ∃ l, a y < w l ∧ w l ≤ a z ∧ i = if a z < v then j else q z

def Live (w : ℕ → ℕ) (v : ℕ) (a : V → ℕ) (j : C) (q : V → C) (y z : V) (i : C) :=
  (a y < v ∧ a z < v ∧ i=j) ∨ Across w v a j q y z i ∨ Across w v a j q z y i

omit [DecidableEq V] in
lemma Live.flip {y z : V} {i : C} (h : Live w v a j q y z i) : Live w v a j q z y i := by
  rcases h with ⟨p,r,e⟩|h|h
  · exact .inl ⟨r,p,e⟩
  · exact .inr (.inr h)
  exact .inr (.inl h)

def Centre (S : Finset V) (u v s : ℕ) (j : Fin k) (f : Cuts.Money k) :=
  ∃ (c : V → V → Fin k) (a : V → ℕ) (q : V → Fin k),
    (∀ x y, c x y = c y x) ∧
    (∀ l, mass c S {l} = 2*(f l + if l=j then toll v s else 0)) ∧
    (∀ y ∈ S, a y < u) ∧
    (∀ t ≤ u, t ≤ s ∨ v ≤ t → (front S a t).card = t) ∧
    (∀ y ∈ S, ∀ z ∈ S, ∀ b, Blade c S y (z,b) → a y < v ∧ a z < v ∧ c y z = j) ∧
    ∀ y ∈ S, ∀ z ∈ S, a y < a z → (a y < s ∨ v ≤ a z) →
      c y z = if a z < v then j else q z

lemma baseSize {f : Cuts.Money k} (p : Base v s u f) : v ≤ u := by
  induction p with
  | ground _ => exact le_rfl
  | grow _ _ ih => exact Nat.le_succ_of_le ih

lemma centre (j : Fin k) (sv : s ≤ v) {f : Cuts.Money k} (pl : Base v s u f)
    (S : Finset V) (hu : S.card = u) : Centre S u v s j f := by
  induction pl generalizing S with
  | ground pl =>
    obtain ⟨c,Y,q,sc,m,h,cy,pick⟩ := initial j sv pl S hu
    have e : Y = S := eq_of_subset_of_card_le h.sub (by omega)
    subst Y
    obtain ⟨D,ds,l,g,_⟩ := pick s sv (.inl le_rfl)
    obtain ⟨a,small,count⟩ := indexSet D
    let b := fun z => if z ∈ D then a z else s
    have lt (z) (hz : z ∈ S) : b z < v := by
      by_cases zd : z ∈ D
      · simp only [b,if_pos zd]
        have := small z zd
        omega
      have ne : v ≠ s := fun eq => zd ((eq_of_subset_of_card_le ds (by omega)).symm ▸ hz)
      simp [b,zd,show s < v by omega]
    refine ⟨c,b,q,sc,m,lt,?_,fun y hy z hz x r => ⟨lt _ hy,lt _ hz,h.hub y hy z hz x r⟩,?_⟩
    · intro t tv ok
      rcases ok with ts|vt
      · have eq : front S b t = front D a t := by
          ext z
          by_cases m : z ∈ D
          · simp [front,b,m,ds m]
          simp [front,b,m,show ¬ s<t by omega]
        rw [eq,count t (by omega)]
      rw [show t=v by omega,front,filter_true_of_mem lt,hu]
    intro y _ z hz _ lo
    have yd : y ∈ D := by
      by_contra out
      have := lt _ hz
      rw [show b y = s by simp [b,out]] at lo
      omega
    rw [if_pos (lt _ hz)]
    exact g le_rfl y yd z hz
  | @grow u f pl i ih =>
    obtain ⟨w,hw⟩ := card_pos.mp (show 0 < S.card by omega)
    let T := S.erase w
    have ht : T.card = u := by have := card_erase_add_one hw;unfold T;omega
    have fresh : w ∉ T := by simp [T]
    obtain ⟨c,a,q,sc,m,lt,count,g,paid⟩ := ih T ht
    have vu := baseSize pl
    have ne {y} (hy : y ∈ T) : y ≠ w := fun e => fresh (e ▸ hy)
    rw [show S = insert w T from (insert_erase hw).symm]
    let l := fun _ : V => i
    let q' := fun y => if y=w then i else q y
    let b := fun y => if y=w then u else a y
    have all (y) (hy : y ∈ insert w T) : b y < u+1 := by
      rcases mem_insert.mp hy with rfl|yt
      · simp [b]
      simp [b,ne yt,Nat.lt_succ_of_lt (lt y yt)]
    refine ⟨Nested.extend c w l,b,q',esym sc w l,?_,all,?_,?_,?_⟩
    · intro z
      have a1 := mass_step c fresh (Subset.refl T) i i z
      rw [m,ht] at a1
      simp only [ite_self,Nat.sub_self,add_zero] at a1
      unfold l
      rw [a1]
      dsimp only
      omega
    · intro t tu ok
      by_cases e : t=u+1
      · rw [e,front,filter_true_of_mem all,card_insert_of_not_mem fresh,ht]
      have eq : front (insert w T) b t = front T a t := by
        ext z
        by_cases zy : z=w
        · subst z
          simp [front,b,fresh,show ¬ u < t by omega]
        simp [front,b,zy]
      rw [eq,count _ (by omega) ok]
    · intro y hy z hz x blade
      rcases mem_insert.mp hy with e|yt
      · subst y
        exact (blade.spokes (by simp [Nested.extend,l])).elim
      rcases mem_insert.mp hz with e|zt
      · subst z
        exact (blade.first (by simp [Nested.extend,l])).elim
      rcases mem_insert.mp blade.right with e|xt
      · change x=w at e
        subst x
        exact (blade.second (by simp [Nested.extend,l])).elim
      simpa [Nested.extend,b,ne yt,ne zt] using g y yt z zt x (keep fresh yt zt xt blade)
    intro y hy z hz ltz ok
    rcases mem_insert.mp hz with rfl|zt
    · rw [esym sc]
      simp [b,q',Nested.extend,l,show ¬ u < v by omega]
    rcases mem_insert.mp hy with rfl|yt
    · have := lt z zt
      simp [b,ne zt] at ltz
      omega
    simp only [b,if_neg (ne yt),if_neg (ne zt)] at ltz ok
    simpa [b,q',Nested.extend,ne yt,ne zt] using paid y yt z zt ltz ok

end Rainbow.Cascade
end

/- Batches.lean -/
section
open Finset
namespace Rainbow.Cascade
open Cuts Nested Long
variable {k x u v s N r h : ℕ} {w : ℕ → ℕ}

/-- The same induction builds the account from the narrow end and consumes it
    from the wide end. No recursion is needed on the colour distribution. -/
lemma bank (hk : 1 ≤ k) (bn : 4*k ≤ N) (start : w 0 = 1) (mono : Monotone w)
    (ratio : ∀ i, k*w (i+1) ≤ N*w i) (h : ℕ) :
    ∃ (P : Pool k) (C : ℕ), ready P C ∧ (h = 0 ∧ P = emptyPool ∧ C = 0 ∨ k*w h ≤ C) ∧
      ∀ x ≥ N, w h ≤ u → Serve w u v s (w h) x P C →
        Serve (k:=k) w u v s 1 (x+h*N) emptyPool 0 := by
  have pn : 0 < N := by omega
  have pos (i : ℕ) : 0 < w i := by have := mono (Nat.zero_le i);omega
  induction h with
  | zero =>
    exact ⟨emptyPool,0,fun e he => funext fun i => Nat.eq_zero_of_le_zero
      ((single_le_sum (f:=e) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans he.le),
      .inl ⟨rfl,rfl,rfl⟩, fun x _ _ p => by simpa [start] using p⟩
  | succ h ih =>
    obtain ⟨P,C,ok,big,consume⟩ := ih
    have good : ready (withPackets P N (w h)) (C+N*w h) := by
      rcases big with ⟨rfl,rfl,rfl⟩|large
      · rw [start]
        intro e he
        exact ⟨0,e,rfl,Long.units N e (by simpa using he),by simp⟩
      exact with_ready ok (pos _) large
    refine ⟨_,_,good,.inr ((ratio h).trans (Nat.le_add_left ..)),?_⟩
    intro x nx le p
    have l := mono (Nat.le_succ h)
    have sm := l.trans le
    have a := batch pn p l ⟨h,rfl⟩ sm (fun y hy => outside6 sm (by omega) (by omega))
    rw [Nat.succ_mul,add_comm (h*N),← add_assoc]
    exact consume _ (by omega) sm a

theorem payments (hk : 1 ≤ k) (bn : 4*k ≤ N) (nx : N ≤ x) (start : w 0 = 1)
    (mono : Monotone w) (ratio : ∀ i, k*w (i+1) ≤ N*w i) (hh : h ≠ 0)
    (vu : v ≤ w h) (big : k*k ≤ x*w h)
    (e : Money k) (sum : (∑ i, e i) = seed (w h) v s + bill (w h) (x+h*N)) :
    Ledger w (w h) v s 1 (x+h*N) e := by
  obtain ⟨P,C,ok,b,consume⟩ := bank (u:=w h) (v:=v) (s:=s) hk bn start mono ratio h
  have pay := b.resolve_left (fun a => hh a.1)
  have pos : 0 < w h := by have := mono (Nat.zero_le h);omega
  have readyAll := with_ready (N:=x) ok pos pay
  have p := openBank (w:=w) (s:=s) hk vu (big.trans (Nat.le_add_left ..))
    (pay.trans (Nat.le_add_right ..)) readyAll
  have q := batch (show 0 < x by omega) p le_rfl ⟨h,rfl⟩ le_rfl (fun _ _ => safe6 hk big)
  rw [zero_add] at q
  obtain ⟨f,g,u,z,eq⟩ := consume x nx le_rfl q e (by simpa using sum)
  change g = 0 at z
  have : e = f := funext fun i => by simpa [z] using eq i
  rwa [this]

end Rainbow.Cascade
end

/- Layers.lean -/
section
open Finset
namespace Rainbow.Cascade
open Nested Long
variable {V C : Type*} [DecidableEq V] {c : V → V → C} {w : ℕ → ℕ}
  {S Y D : Finset V} {x y z : V} {j i : C} {p q : V → C} {rnk : V → ℕ} {v : ℕ}

structure Bands (c : V → V → C) (S Y : Finset V) (w : ℕ → ℕ) (v : ℕ) (rnk : V → ℕ) (j : C) (q p : V → C) : Prop where
  out : ∀ x ∈ S, x ∉ Y → ∀ y z, Blade c S x (y,z) → c x y = p x ∨ c x z = p x
  hub : ∀ x ∈ Y, ∀ y ∈ Y, ∀ z, Blade c S x (y,z) → Live w v rnk j q x y (c x y)
  sub : Y ⊆ S

lemma addPoint (sym : ∀ x y, c x y = c y x) (h : Bands c S Y w v rnk j q p)
    (fresh : x ∉ S) (sub : D ⊆ Y) (i a : C)
    (same : ∀ y ∈ S, y ∉ Y → ∀ z ∈ D, c y z = p y)
    (sep : ∀ y ∈ D, ∀ z ∈ Y, z ∉ D → Live w v rnk j q y z (c y z)) :
    Bands (extend c x (fun y => if y ∈ D then i else a)) (insert x S) Y w v rnk j q
      (fun y => if y=x then i else p y) := by
  let l := fun y => if y ∈ D then i else a
  let f := extend c x l
  have ne {u : V} (u0 : u ∈ S) : u ≠ x := fun e => fresh (e ▸ u0)
  have side (u v : V) (hu : u ∈ S) (out : u ∉ Y) (hv : v ∈ S)
      (b : Blade f (insert x S) u (v,x)) : f u v = p u := by
    have vd : v ∈ D := by
      by_contra vd
      apply b.second
      have ud : u ∉ D := fun q => out (sub q)
      simp [f,l,extend,ne hu,ne hv,vd,ud]
    simpa [f,extend,ne hu,ne hv] using same u hu out v vd
  refine ⟨?_,?_,h.sub.trans (subset_insert ..)⟩
  · intro u hu out v w b
    rcases mem_insert.mp hu with rfl|us
    · rw [if_pos rfl]
      by_cases d : v ∈ D
      · left; simp [extend,d]
      right
      by_cases e : w ∈ D
      · simp [extend,e]
      exact (b.spokes (by simp [extend,d,e])).elim
    rw [if_neg (ne us)]
    rcases mem_insert.mp b.left with hx|vs
    · change v=x at hx
      subst v
      have ws := (mem_insert.mp b.right).resolve_left b.lr.symm
      exact Or.inr (side u w us out ws (flip (esym sym _ _) b))
    rcases mem_insert.mp b.right with hx|ws
    · change w=x at hx
      subst w
      exact Or.inl (side u v us out vs b)
    change v ∈ S at vs
    change w ∈ S at ws
    simpa [extend,ne us,ne vs,ne ws] using h.out u us out v w (keep fresh us vs ws b)
  intro u hu v hv w b
  have us := h.sub hu
  have vs := h.sub hv
  have nu := ne us
  have nv := ne vs
  simp only [extend,if_neg nu,if_neg nv]
  rcases mem_insert.mp b.right with hx|ws
  · change w=x at hx
    subst w
    by_cases d : u ∈ D <;> by_cases e : v ∈ D
    · exact (b.second (by simp [extend,nu,nv,d,e])).elim
    · exact sep u d v hv e
    · rw [sym];exact (sep v e u hu d).flip
    · exact (b.second (by simp [extend,nu,nv,d,e])).elim
  exact h.hub u hu v hv w (keep fresh us vs ws b)




variable {u k s l n : ℕ}

def Layout (S : Finset V) (w : ℕ → ℕ) (u v s t : ℕ) (j : Fin k) (f : Cuts.Money k) :=
  ∃ (c : V → V → Fin k) (Y : Finset V) (rnk : V → ℕ) (p q : V → Fin k),
    (∀ x y, c x y = c y x) ∧
    (∀ l, mass c S {l} = 2*(f l + if l=j then toll v s else 0)) ∧
    Bands c S Y w v rnk j q p ∧ (∀ y ∈ Y, rnk y < u) ∧
    (∀ d ≤ u, d ≤ s ∨ v ≤ d → (front Y rnk d).card = d) ∧
    (∀ y ∈ Y, ∀ z ∈ Y, rnk y < rnk z → (rnk y < s ∨ v ≤ rnk z) →
      c y z = if rnk z < v then j else q z) ∧
    ∀ y ∈ S, y ∉ Y → ∀ z ∈ front Y rnk t, c y z = p y

set_option maxHeartbeats 750000 in
theorem build (j : Fin k) (sv : s ≤ v) (gap : ∀ i, w i ≤ s ∨ v ≤ w i)
    {f : Cuts.Money k} (pl : Ledger w u v s l n f) (S : Finset V) (hu : S.card = u+n) :
    l ≤ u ∧ Layout S w u v s l j f := by
  induction pl generalizing S with
  | base p =>
    obtain ⟨c,r,q,sc,m,lt,card,b,sep⟩ := centre j sv p S hu
    exact ⟨le_rfl,c,S,r,q,q,sc,m,⟨fun _ h n => (n h).elim,
      fun y hy z hz x t => .inl (b y hy z hz x t),Subset.rfl⟩,lt,card,sep,
      fun _ h n => (n h).elim⟩
  | @step l d y g _ le ok i a ih =>
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < S.card by omega)
    let T := S.erase z
    have ht : T.card = u+y := by have := card_erase_add_one hz;unfold T;omega
    have fresh : z ∉ T := by simp [T]
    obtain ⟨lu,c,Y,r,p,q,sc,m,h,lt,card,sep,all⟩ := ih T ht
    obtain ⟨b,rfl⟩ := ok
    let D := front Y r (w b)
    have ds : D ⊆ Y := filter_subset _ _
    have du := le.trans lu
    have dc : D.card = w b := card _ du (gap b)
    have cut (x) (hx : x ∈ D) (t) (mt : t ∈ Y) (out : t ∉ D) :
        Live w v r j q x t (c x t) := by
      have rx := (mem_filter.mp hx).2
      have rt : w b ≤ r t := le_of_not_gt fun e => out (mem_filter.mpr ⟨mt,e⟩)
      exact .inr (.inl ⟨b,rx,rt,sep x (ds hx) t mt (rx.trans_le rt)
        ((gap b).imp (rx.trans_le ·) (·.trans rt))⟩)
    have old (x) (hx : x ∈ T) (o : x ∉ Y) (t) (mt : t ∈ D) :=
      all x hx o t (front_le le mt)
    have mark := addPoint sc h fresh ds i a old cut
    rw [show S = insert z T from (insert_erase hz).symm]
    refine ⟨du,_,_,_,_,_,esym sc _ _,?_,mark,lt,card,?_,?_⟩
    · intro t
      rw [mass_step c fresh (ds.trans h.sub),m,dc,ht]
      dsimp only
      omega
    · intro x hx t mt l g
      have nx : x ≠ z := fun e => fresh (e ▸ h.sub hx)
      have nt : t ≠ z := fun e => fresh (e ▸ h.sub mt)
      simpa [Nested.extend,nx,nt] using sep x hx t mt l g
    intro x hx out t mt
    have nt : t ≠ z := fun e => fresh (e ▸ h.sub (ds mt))
    rcases mem_insert.mp hx with rfl|xt
    · simp [Nested.extend,D,mt]
    simp [Nested.extend,show x ≠ z from fun e => fresh (e ▸ xt),nt,old x xt out t mt]

end Rainbow.Cascade
end

/- Hollow.lean -/
section
open Finset
namespace Rainbow.Cascade
open Cuts Nested Long
variable {k x u v s N r h : ℕ} {w : ℕ → ℕ}

/-- The same induction builds the account from the narrow end and consumes it
    from the wide end. No recursion is needed on the colour distribution. -/
lemma stock {D : ℕ} (hk : 1 ≤ k) (bn : 4*k ≤ N) (start : k*w 0 ≤ D) (pos : ∀ i, 0 < w i) (mono : Monotone w)
    (ratio : ∀ i, k*w (i+1) ≤ N*w i) (h : ℕ) :
    ∃ (P : Pool k) (C : ℕ), ready P C ∧ k*w h ≤ C ∧
      ∀ x ≥ N, w h ≤ u → Serve w u v s (w h) x P C →
        Serve (k:=k) w u v s (w 0) (x+h*N) (fun e => (∑ i, e i) = D) D := by
  have pn : 0 < N := by omega
  induction h with
  | zero =>
    exact ⟨_,D,fun _ he => he,start,fun x _ _ p => by simpa using p⟩
  | succ h ih =>
    obtain ⟨P,C,ok,big,consume⟩ := ih
    have good : ready (withPackets P N (w h)) (C+N*w h) := with_ready ok (pos _) big
    refine ⟨_,_,good,(ratio h).trans (Nat.le_add_left ..),?_⟩
    intro x nx le p
    have l := mono (Nat.le_succ h)
    have sm := l.trans le
    have a := batch pn p l ⟨h,rfl⟩ sm (fun y hy => outside6 sm (by omega) (by omega))
    rw [Nat.succ_mul,add_comm (h*N),← add_assoc]
    exact consume _ (by omega) sm a

end Rainbow.Cascade
end
