import Rainbow.LongCore0

/- Run.lean -/
section
open Finset
namespace Rainbow.Long
open Nested
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T X Y Z : Finset V} {B D F : Finset C} {c : V → V → C}
  {v w y z x : V} {b A d q a t : ℕ}

variable {a' u : V} {m n : ℕ} {P Q : Finset C}

noncomputable def ink (c : V → V → C) (u v x : V) : Finset C := {c u v,c u x,c v x}

inductive Run (c : V → V → C) (S : Finset V) : ℕ → V → V → Finset V → Finset C → Prop
  | nil {u} : u ∈ S → Run c S 0 u u {u} ∅
  | step {n u v x w T P} : u ∈ S → Blade c S u (v,x) → Run c S n v w T P →
      u ∉ T → x ∉ T → Disjoint (ink c u v x) P →
      Run c S (n+1) u w (insert u (insert x T)) (ink c u v x ∪ P)

lemma Run.ends (p : Run c S n v w T P) : v ∈ T ∧ w ∈ T := by
  induction p with
  | nil => simp
  | step _ _ _ _ _ _ ih => exact ⟨mem_insert_self ..,mem_insert_of_mem (mem_insert_of_mem ih.2)⟩

lemma Run.count (p : Run c S n v w T P) : T.card ≤ 2*n+1 ∧ P.card ≤ 3*n := by
  induction p with
  | nil => simp
  | @step m u v x w T P _ _ _ _ _ _ ih =>
    have a := card_insert_le x T
    have b := card_insert_le u (insert x T)
    have d : (ink c u v x).card ≤ 3 := ChainRate.three_colours ..
    have e := card_union_le (ink c u v x) P
    constructor <;> omega

lemma single (hu : v ∈ S) (h : Blade c S v (w,x)) :
    Run c S 1 v w (insert v (insert x {w})) (ink c v w x) := by
  simpa only [union_empty] using Run.step hu h (Run.nil h.left)
    (by simpa using h.vl) (by simpa using h.lr.symm) (disjoint_empty_right _)

lemma Run.join (p : Run c S m u v T P) (q : Run c S n v w Y Q)
    (apart : ∀ a ∈ T, a ∈ Y → a = v) (diff : Disjoint P Q) :
    Run c S (m+n) u w (T ∪ Y) (P ∪ Q) := by
  induction p with
  | @nil v hv =>
    rw [zero_add,empty_union,union_eq_right.mpr (singleton_subset_iff.mpr q.ends.1)]
    exact q
  | @step m u v x z T P h b p ut xt dis ih =>
    have small : ∀ a ∈ T, a ∈ Y → a=z :=
      fun a ha => apart a (mem_insert_of_mem (mem_insert_of_mem ha))
    have d := disjoint_union_left.mp diff
    rw [Nat.succ_add,insert_union,insert_union,union_assoc]
    apply Run.step h b (ih q small d.2)
    · exact fun a => (mem_union.mp a).elim ut fun e =>
        ut ((apart u (mem_insert_self ..) e).symm ▸ p.ends.2)
    · exact fun a => (mem_union.mp a).elim xt fun e =>
        xt ((apart x (mem_insert_of_mem (mem_insert_self ..)) e).symm ▸ p.ends.2)
    exact disjoint_union_right.mpr ⟨dis,d.1⟩

lemma Run.reverse (sc : ∀ u v, c u v = c v u) (p : Run c S n v w T P) :
    Run c S n w v T P := by
  induction p with
  | nil h => exact .nil h
  | @step m u v x z T P h b p ut xt dis ih =>
    have g : Blade c S v (u,x) :=
      ⟨h,b.right,b.vl.symm,b.lr,b.vr,by change c v u ≠ c v x;rw [sc];exact b.first,
        by change c v u ≠ c u x;rw [sc];exact b.spokes,b.second.symm⟩
    have d : ink c v u x = ink c u v x := by
      ext i
      simp [ink,sc v u,or_comm]
    have t := single b.left g
    rw [d] at t
    have z1 := ih.join t (by
      intro a ha m
      simp only [mem_insert,mem_singleton] at m
      rcases m with rfl|rfl|rfl
      · rfl
      · exact (xt ha).elim
      exact (ut ha).elim) dis.symm
    rw [union_comm P,show T ∪ insert v (insert x {u}) = insert u (insert x T) by
      ext a
      simp only [mem_union,mem_insert,mem_singleton]
      have : a=v → a ∈ T := fun e => e.symm ▸ p.ends.1
      tauto] at z1
    exact z1

def Clear (c : V → V → C) (S : Finset V) (n : ℕ) (v w : V) (U : Finset V) (F : Finset C) :=
  ∃ T P, Run c S n v w T P ∧ Disjoint T U ∧ Disjoint P F

lemma Clear.reverse (sc : ∀ u v, c u v = c v u) (p : Clear c S n v w X F) :
    Clear c S n w v X F := by
  obtain ⟨T,P,g,a,b⟩ := p
  exact ⟨T,P,g.reverse sc,a,b⟩

lemma Clear.join (p : Run c S m u v T P)
    (q : Clear c S n v w (T.erase v ∪ X) (P ∪ F))
    (a : Disjoint T X) (b : Disjoint P F) : Clear c S (m+n) u w X F := by
  obtain ⟨Y,Q,g,e,f⟩ := q
  obtain ⟨l,k⟩ := disjoint_union_right.mp e
  obtain ⟨s,r⟩ := disjoint_union_right.mp f
  exact ⟨_,_,p.join g (fun z hz zy => by
    by_contra ne;exact disjoint_left.mp l zy (mem_erase.mpr ⟨ne,hz⟩)) s.symm,
    disjoint_union_left.mpr ⟨a,k⟩,disjoint_union_left.mpr ⟨b,r⟩⟩

lemma clearOne (hv : v ∈ S) (h : Blade c S v (w,x)) (v0 : v ∉ X)
    (w0 : w ∉ X) (x0 : x ∉ X) (av : Avoid c v w x F) : Clear c S 1 v w X F :=
  ⟨_,_,single hv h,by simp [v0,w0,x0],by simpa [ink,Avoid] using av⟩

def Supply (c : V → V → C) (S : Finset V) (v : V) (n h : ℕ) :=
  ∀ U : Finset V, ∀ F : Finset C, U.card ≤ h → F.card ≤ h → v ∉ U →
    ∃ w, Clear c S n v w U F

def Port (q : ℕ) (c : V → V → C) (S : Finset V) (v w : V) (i : C) :=
  v ≠ w ∧ ∀ U : Finset V, ∀ F : Finset C, U.card ≤ q → F.card ≤ q →
    v ∉ U → w ∉ U → i ∉ F → ∃ n, (n=1 ∨ n=2) ∧ Clear c S n v w U F

lemma Port.reverse {i : C} (sc : ∀ u v, c u v = c v u) (p : Port q c S v w i) :
    Port q c S w v i := by
  refine ⟨p.1.symm,fun U F a b h g e => ?_⟩
  obtain ⟨n,l,d⟩ := p.2 U F a b g h e
  exact ⟨n,l,d.reverse sc⟩

end Rainbow.Long
end

/- Labels.lean -/
section
open Finset
namespace Rainbow.Long
open Nested
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T X Y Z : Finset V} {B D F : Finset C} {c : V → V → C}
  {v w y z x : V} {b A d q a t : ℕ}

open ChainRate
variable {m n : ℕ}

def Ordered (m i j : ℕ) := loose m i j ∧ i < j
def Lab (c : V → V → C) (n : ℕ) (v : V) (T : Finset V) (P : Finset C) :=
  ∃ f : ℕ → V, f 0 = v ∧ (∀ i ≤ 2*n, f i ∈ T) ∧ (∀ i ≤ 2*n, ∀ j ≤ 2*n, f i = f j → i=j) ∧
    (∀ i j, Ordered n i j → c (f i) (f j) ∈ P) ∧
    ∀ i j, Ordered n i j → ∀ a b, Ordered n a b → c (f i) (f j) = c (f a) (f b) → i=a ∧ j=b

omit [DecidableEq V] [DecidableEq C] in
lemma front {f : ℕ → V} {i j : ℕ} (h : Ordered (n+1) i j) (u : f 0 = v)
    (l : f 1 = x) (r : f 2 = w) :
    (i=0 ∧ j=1 ∧ c (f i) (f j) = c v x) ∨
    (i=0 ∧ j=2 ∧ c (f i) (f j) = c v w) ∨
    (i=1 ∧ j=2 ∧ c (f i) (f j) = c x w) ∨
    (2 ≤ i ∧ 2 ≤ j ∧ Ordered n (i-2) (j-2)) := by
  obtain ⟨⟨_,k,hk,a,b,d,e⟩,lt⟩ := h
  by_cases s : k=0
  · rcases (show (i=0 ∧ j=1) ∨ (i=0 ∧ j=2) ∨ (i=1 ∧ j=2) by omega) with
      ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [u,l,r]
  exact .inr (.inr (.inr ⟨by omega,by omega,⟨by omega,k-1,by omega,by omega,by omega,
    by omega,by omega⟩,by omega⟩))

set_option maxHeartbeats 2100000 in
lemma label (sc : ∀ u v, c u v = c v u) (p : Run c S n v w T F) : Lab c n v T F := by
  induction p with
  | @nil u h =>
    refine ⟨fun _ => u,rfl,fun _ _ => mem_singleton_self _,by intros;omega,?_,?_⟩
    · rintro i j ⟨⟨_,k,h,_⟩,_⟩;omega
    rintro i j ⟨⟨_,k,h,_⟩,_⟩;omega
  | @step n u v x w T P h b p ut xt dis ih =>
    obtain ⟨f,f0,im,inj,col,rain⟩ := ih
    let g := fun i : ℕ => if i=0 then u else if i=1 then x else f (i-2)
    have g0 : g 0 = u := rfl
    have g1 : g 1 = x := rfl
    have g2 : g 2 = v := f0
    have old (i) (l : 2 ≤ i) : g i = f (i-2) := by simp [g,show i≠0 by omega,show i≠1 by omega]
    have ux : u ≠ x := b.vr
    have back (i) (l : 2 ≤ i) (e : i ≤ 2*(n+1)) : g i ∈ T := by rw [old _ l];exact im _ (by omega)
    have pos (i) (l : i ≤ 2*(n+1)) :
        (i=0 ∧ g i = u) ∨ (i=1 ∧ g i = x) ∨ (2 ≤ i ∧ g i ∈ T) := by
      rcases (show i=0 ∨ i=1 ∨ 2 ≤ i by omega) with rfl|rfl|m
      · exact .inl ⟨rfl,g0⟩
      · exact .inr (.inl ⟨rfl,g1⟩)
      exact .inr (.inr ⟨m,back i m l⟩)
    have cases (i j) (o : Ordered (n+1) i j) :
        (i=0 ∧ j=1 ∧ c (g i) (g j) = c u x) ∨
        (i=0 ∧ j=2 ∧ c (g i) (g j) = c u v) ∨
        (i=1 ∧ j=2 ∧ c (g i) (g j) = c v x) ∨
        (2 ≤ i ∧ 2 ≤ j ∧ Ordered n (i-2) (j-2) ∧ c (g i) (g j) ∈ P) := by
      have t := front (c:=c) o g0 g1 g2
      rw [sc x v] at t
      rcases t with m|m|m|⟨a,d,e⟩
      · exact .inl m
      · exact .inr (.inl m)
      · exact .inr (.inr (.inl m))
      exact .inr (.inr (.inr ⟨a,d,e,by rw [old _ a,old _ d];exact col _ _ e⟩))
    refine ⟨g,g0,?_,?_,?_,?_⟩
    · intro i l
      rcases pos i l with m|m|m <;> simp [m.2]
    · intro i l j d e
      by_cases h : 2 ≤ i ∧ 2 ≤ j
      · rw [old i h.1,old j h.2] at e
        have := inj _ (by omega) _ (by omega) e
        omega
      have a := pos i l
      have b := pos j d
      rcases a with p1|p1|p1 <;> rcases b with p2|p2|p2
      · omega
      · exact (ux (p1.2.symm.trans (e.trans p2.2))).elim
      · exact (ut ((e.symm.trans p1.2) ▸ p2.2)).elim
      · exact (ux (p2.2.symm.trans (e.symm.trans p1.2))).elim
      · omega
      · exact (xt ((e.symm.trans p1.2) ▸ p2.2)).elim
      · exact (ut ((e.trans p2.2) ▸ p1.2)).elim
      · exact (xt ((e.trans p2.2) ▸ p1.2)).elim
      · omega
    · intro i j l
      rcases cases _ _ l with m|m|m|m
      · simp [ink,m.2.2]
      · simp [ink,m.2.2]
      · simp [ink,m.2.2]
      exact mem_union_right _ m.2.2.2
    intro i j l a d t e
    have no1 : c u v ∉ P := disjoint_left.mp dis (by simp [ink])
    have no2 : c u x ∉ P := disjoint_left.mp dis (by simp [ink])
    have no3 : c v x ∉ P := disjoint_left.mp dis (by simp [ink])
    have h1 : c u v ≠ c u x := b.spokes
    have h2 : c u v ≠ c v x := b.first
    have h3 : c u x ≠ c v x := b.second
    have new1 := cases _ _ l
    have new2 := cases _ _ t
    by_cases m : 2 ≤ i ∧ 2 ≤ j ∧ 2 ≤ a ∧ 2 ≤ d
    · rw [old i m.1,old j m.2.1,old a m.2.2.1,old d m.2.2.2] at e
      have o1 : Ordered n (i-2) (j-2) := by rcases new1 with q|q|q|q <;> first | omega | exact q.2.2.1
      have o2 : Ordered n (a-2) (d-2) := by rcases new2 with q|q|q|q <;> first | omega | exact q.2.2.1
      have := rain _ _ o1 _ _ o2 e
      omega
    rcases new1 with l1|l1|l1|l1 <;> rcases new2 with l2|l2|l2|l2
    · omega
    · exact (h1.symm (l1.2.2.symm.trans (e.trans l2.2.2))).elim
    · exact (h3 (l1.2.2.symm.trans (e.trans l2.2.2))).elim
    · exact (no2 ((e.symm.trans l1.2.2) ▸ l2.2.2.2)).elim
    · exact (h1 (l1.2.2.symm.trans (e.trans l2.2.2))).elim
    · omega
    · exact (h2 (l1.2.2.symm.trans (e.trans l2.2.2))).elim
    · exact (no1 ((e.symm.trans l1.2.2) ▸ l2.2.2.2)).elim
    · exact (h3.symm (l1.2.2.symm.trans (e.trans l2.2.2))).elim
    · exact (h2.symm (l1.2.2.symm.trans (e.trans l2.2.2))).elim
    · omega
    · exact (no3 ((e.symm.trans l1.2.2) ▸ l2.2.2.2)).elim
    · exact (no2 ((e.trans l2.2.2) ▸ l1.2.2.2)).elim
    · exact (no1 ((e.trans l2.2.2) ▸ l1.2.2.2)).elim
    · exact (no3 ((e.trans l2.2.2) ▸ l1.2.2.2)).elim
    · omega


def Inside (c : V → V → C) (S : Finset V) (m : ℕ) :=
  ∃ f : ℕ → V, (∀ i ∈ range (2*m+1), f i ∈ S) ∧ Set.InjOn f ↑(range (2*m+1)) ∧
    ∀ x ∈ range (2*m+1), ∀ y ∈ range (2*m+1), loose m x y →
    ∀ u ∈ range (2*m+1), ∀ v ∈ range (2*m+1), loose m u v →
      c (f x) (f y) = c (f u) (f v) → (x=u ∧ y=v) ∨ (x=v ∧ y=u)

omit [DecidableEq V] [DecidableEq C] in
lemma Inside.copy (p : Inside c S m) :
    Graph.Copy c (range (2*m+1)) (loose m) := by
  obtain ⟨f,_,a,b⟩ := p
  exact ⟨f,a,b⟩

lemma Run.sub (p : Run c S n v w T F) : T ⊆ S := by
  induction p with
  | nil h => simpa using h
  | step h b _ _ _ _ ih => exact insert_subset h (insert_subset b.right ih)

theorem copy (sc : ∀ u v, c u v = c v u) (p : Run c S n v w T F) (mn : m ≤ n) :
    Inside c S m := by
  obtain ⟨f,_,im,inj,_,rain⟩ := label sc p
  have sort (i j) (e : loose m i j) : Ordered n i j ∨ Ordered n j i := by
    obtain ⟨ne,k,h,a,b,d,g⟩ := e
    rcases lt_or_gt_of_ne ne with l|l
    · exact .inl ⟨⟨ne,k,h.trans_le mn,a,b,d,g⟩,l⟩
    exact .inr ⟨⟨ne.symm,k,h.trans_le mn,d,g,a,b⟩,l⟩
  refine ⟨f,fun i h => p.sub (im i (by have := mem_range.mp h;omega)),?_,?_⟩
  · intro i a j b e
    have := mem_range.mp a
    have := mem_range.mp b
    exact inj i (by omega) j (by omega) e
  intro i _ j _ a u _ y _ b e
  rcases sort i j a with l|l <;> rcases sort u y b with r|r
  · exact .inl (rain _ _ l _ _ r e)
  · exact .inr (rain _ _ l _ _ r (e.trans (sc ..)))
  · exact .inr (rain _ _ l _ _ r ((sc ..).trans e)).symm
  exact .inl (rain _ _ l _ _ r ((sc ..).trans (e.trans (sc ..)))).symm

end Rainbow.Long
end

/- Register.lean -/
section
open Finset
namespace Rainbow.Long
open Nested
variable {I V C : Type*} [DecidableEq V] [DecidableEq C]
  {E : Finset I} {x y : I → V} {S T R : Finset V} {B D : Finset C}
  {c : V → V → C} {F : V → Finset C} {r : V → ℕ} {b A d q L t h₀ : ℕ}

variable {J : Type*} {G : Finset J} {w : J → V}
lemma register {U : Finset V} (H : Caps c S B b A) (_a : MapCap E x S d) (g : MapCap E y S d)
    (inj : Set.InjOn (fun i => (x i,y i)) ↑E) (h : MapCap G w S t) (subU : ∀ i ∈ E, x i ∈ U)
    (F : V → Finset C) (size : ∀ v, (F v).card ≤ q) :
    Few (E ×ˢ G) (fun z => y z.1 ≠ w z.2 ∧ c (y z.1) (w z.2) ∈ F (x z.1))
      (U.card*(q*(2*A)*t)) := by
  classical
  let T := (E ×ˢ G).filter fun z => y z.1 ≠ w z.2 ∧ c (y z.1) (w z.2) ∈ F (x z.1)
  have sub : (T : Set (I × J)).MapsTo (fun z => x z.1) U :=
    fun _ p => subU _ (mem_product.mp (mem_filter.mp p).1).1
  refine ⟨T,?_,fun _ e p => mem_filter.mpr ⟨e,p⟩⟩
  rw [card_eq_sum_card_fiberwise sub,← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro u _
  let W := T.filter fun z => x z.1 = u
  let P := pairs c S (F u)
  have map : (W : Set (I × J)).MapsTo (fun z => (y z.1,w z.2)) P := by
    intro z hz
    obtain ⟨zt,r⟩ := mem_filter.mp hz
    obtain ⟨s,ne,i⟩ := mem_filter.mp zt
    obtain ⟨e,j⟩ := mem_product.mp s
    exact mem_pairs.mpr ⟨g.sub _ e,h.sub _ j,ne,r ▸ i⟩
  have cap : P.card ≤ q*(2*A) :=
    (mass_bound c S (F u) A (fun i _ => H.all i)).trans (Nat.mul_le_mul_right _ (size u))
  apply le_trans _ (Nat.mul_le_mul_right t cap)
  change W.card ≤ P.card*t
  rw [card_eq_sum_card_fiberwise map,← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro p _
  apply le_trans _ (h.cap p.2)
  apply card_le_card_of_injOn Prod.snd
  · intro z hz
    obtain ⟨m,l⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨(mem_product.mp (mem_filter.mp (mem_filter.mp m).1).1).2,(Prod.mk.inj l).2⟩
  intro z hz s hs e
  obtain ⟨m,l⟩ := mem_filter.mp hz
  obtain ⟨n,r⟩ := mem_filter.mp hs
  exact Prod.ext (inj (mem_product.mp (mem_filter.mp (mem_filter.mp m).1).1).1
    (mem_product.mp (mem_filter.mp (mem_filter.mp n).1).1).1
    (Prod.ext ((mem_filter.mp m).2.trans (mem_filter.mp n).2.symm)
      (congrArg Prod.fst (l.trans r.symm)))) e


def Cheap (h₀ : ℕ) (c : V → V → C) (E : Finset I) (x y : I → V) (M : ℕ) :=
  ∀ F : V → Finset C, (∀ v, (F v).card ≤ (h₀+1)) →
    Few (E ×ˢ E) (fun z => y z.1 ≠ x z.2 ∧ c (y z.1) (x z.2) ∈ F (x z.1))
      (10000000000000*((h₀+1)*M)^2)

omit [DecidableEq V] [DecidableEq C] in
lemma Cheap.rest {G : Finset I} (h : Cheap h₀ c E x y L) (s : G ⊆ E) : Cheap h₀ c G x y L := by
  intro F size
  obtain ⟨P,p,hit⟩ := h F size
  exact ⟨P,p,fun i m => hit i (product_subset_product s s m)⟩

lemma thin (H : Caps c S B b A) (a : MapCap E x S d) (g : MapCap E y S d)
    (inj : Set.InjOn (fun i => (x i,y i)) ↑E)
    (tp : 0 < t) (lim : S.card*A*t ≤ (d*b)^2) (bal : A*d ≤ t*(d*b))
    (size : E.card ≤ 10000000000*((h₀+1)*(d*b))) :
    ∃ U ⊆ E, E.card ≤ 2*U.card ∧ Cheap h₀ c U x y (d*b) := by
  classical
  let P := S.filter fun v => t < (E.filter fun i => x i = v).card
  let G := E.filter fun i => x i ∈ P
  let L := E \ G
  have gp : G ⊆ E := filter_subset _ _
  have lp : L ⊆ E := sdiff_subset
  have tot : L.card + G.card = E.card := card_sdiff_add_card_eq_card gp
  by_cases small : E.card ≤ 2*L.card
  · refine ⟨L,lp,small,?_⟩
    have cap : MapCap L x S t := by
      refine ⟨(a.rest lp).sub,fun v => ?_⟩
      by_contra! bad
      obtain ⟨i,hi⟩ := card_pos.mp (tp.trans bad)
      obtain ⟨h,e⟩ := mem_filter.mp hi
      exact (mem_sdiff.mp h).2 (mem_filter.mpr ⟨lp h,mem_filter.mpr ⟨a.sub _ (lp h),by
        rw [e];exact bad.trans_le (card_le_card (filter_subset_filter _ lp))⟩⟩)
    intro F f
    apply (register H (a.rest lp) (g.rest lp) (inj.mono lp) cap cap.sub F f).weaken
    linarith only [Nat.mul_le_mul_left (h₀+1) lim, Nat.zero_le ((h₀+1)*(d*b)^2), Nat.zero_le (h₀*(h₀+1)*(d*b)^2)]
  refine ⟨G,gp,by omega,?_⟩
  have cnt : P.card*t ≤ E.card := by
    calc
      _ = ∑ _i ∈ P, t := by simp
      _ ≤ ∑ i ∈ P, (E.filter fun j => x j = i).card :=
        sum_le_sum fun _ hi => (mem_filter.mp hi).2.le
      _ ≤ E.card := by
        rw [sum_card_fiberwise_eq_card_filter]
        exact card_filter_le ..
  have m : P.card*(A*d) ≤ 10000000000*((h₀+1)*(d*b))*(d*b) := by
    apply (Nat.mul_le_mul_left P.card bal).trans
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (cnt.trans size)
  intro F f
  apply (register H (a.rest gp) (g.rest gp) (inj.mono gp) (a.rest gp)
    (U:=P) (fun _ h => (mem_filter.mp h).2) F f).weaken
  linarith only [Nat.mul_le_mul_left (h₀+1) m,Nat.zero_le (((h₀+1)*(d*b))^2)]

def Gate (c : V → V → C) (S : Finset V) (r : V → ℕ) (F : V → Finset C) :=
  ∀ u ∈ S, ∀ v ∈ S, ∀ z ∈ S, r u ≤ r v →
    Blade c S u (v,z) → c u v ∈ F u ∨ c u z ∈ F u ∨ c v z ∈ F u

omit [DecidableEq V] [DecidableEq C] in
lemma Gate.eq (h : Gate c S r F) {u v z : V}
    (hu : u ∈ S) (hv : v ∈ S) (hz : z ∈ S) (p : r u ≤ r v)
    (a : c u v ∉ F u) (e : c u z ∉ F u) (i : c v z ∉ F u)
    (uv : u ≠ v) (uz : u ≠ z) (vz : v ≠ z) (f : c u v ≠ c v z)
    (g : c u z ≠ c v z) : c u v = c u z := by
  by_contra n
  exact i (((h u hu v hv z hz p ⟨hv,hz,uv,uz,vz,n,f,g⟩).resolve_left a).resolve_left e)

end Rainbow.Long
end

/- Scan.lean -/
section
open Finset
namespace Rainbow.Long
open Nested
variable {I V C : Type*} [DecidableEq V] [DecidableEq C]
  {E : Finset I} {x y : I → V} {S T R : Finset V} {B D : Finset C}
  {c : V → V → C} {F : V → Finset C} {r : V → ℕ} {b A d q L t h₀ : ℕ}
lemma scan (H : Caps c S B b A) (a : MapCap E x S d) (g : MapCap E y S d)
    (inj : Set.InjOn (fun i => (x i,y i)) ↑E)
    (edge : ∀ i ∈ E, x i ≠ y i ∧ c (x i) (y i) ∈ B)
    (h : Gate c S r F) (size : ∀ v, (F v).card ≤ h₀)
    (ca : Cheap h₀ c E x y (d*b)) (cg : Cheap h₀ c E y x (d*b))
    (lim : E.card ≤ 10000000000*((h₀+1)*(d*b)))
    (u : V) (hu : u ∈ S) (root : ∀ i ∈ E, r u ≤ r (x i)) (row : (nbr c S B u).card ≤ d) :
    ∃ Z : Finset C, F u ⊆ Z ∧ Z.card ≤ h₀+1 ∧
      Few E (fun i => u ≠ x i ∧ u ≠ y i ∧ c u (x i) ∉ Z ∧ c u (y i) ∉ Z)
        ((10000000*((h₀+1)*(d*b)))+(d*b+d*b+h₀*(2*A))) := by
  classical
  let T := E.filter fun i => u ≠ x i ∧ u ≠ y i ∧ c u (x i) ∉ F u ∧ c u (y i) ∉ F u ∧ c u (x i) = c u (y i)
  suffices ∃ Z : Finset C, F u ⊆ Z ∧ Z.card ≤ h₀+1 ∧
      Few E (fun i => i ∈ T ∧ c u (y i) ∉ Z) (10000000*((h₀+1)*(d*b))) by
    obtain ⟨Z,sub,sz,cost⟩ := this
    have guard : Few E (fun i => c (x i) (y i) ∈ F u) (h₀*(2*A)) := by
      let G := E.filter fun i => c (x i) (y i) ∈ F u
      refine ⟨G,?_,fun i e z => mem_filter.mpr ⟨e,z⟩⟩
      apply le_trans _ ((mass_bound c S (F u) A (fun i _ => H.all i)).trans
        (Nat.mul_le_mul_right _ (size u)))
      exact card_le_card_of_injOn (fun i => (x i,y i)) (fun i ei => by
        obtain ⟨m,z⟩ := mem_filter.mp ei
        exact mem_pairs.mpr ⟨a.sub i m,g.sub i m,(edge i m).1,z⟩) (inj.mono (filter_subset _ _))
    refine ⟨Z,sub,sz,?_⟩
    have rev := repeatCost H g a (fun _ h1 _ h2 e => inj h1 h2 (congrArg Prod.swap e)) u hu row
    apply (cost.add (((repeatCost H a g inj u hu row).add rev).add guard)).imp
    rintro i hi ⟨ux,uy,nx,ny⟩
    obtain ⟨ne,l⟩ := edge i hi
    have dx : c u (x i) ∉ F u := fun e => nx (sub e)
    have dy : c u (y i) ∉ F u := fun e => ny (sub e)
    by_cases f : c u (x i) = c (x i) (y i)
    · exact .inr (.inl (.inl ⟨ux,ne,f.symm ▸ l,f.symm⟩))
    by_cases z : c u (y i) = c (x i) (y i)
    · exact .inr (.inl (.inr ⟨uy,ne.symm,z.symm ▸ l,(H.sym ..).trans z.symm⟩))
    by_cases hit : c (x i) (y i) ∈ F u
    · exact .inr (.inr hit)
    exact .inl ⟨mem_filter.mpr ⟨hi,ux,uy,dx,dy,h.eq hu (a.sub _ hi) (g.sub _ hi)
      (root i hi) dx dy hit ux uy ne f z⟩,ny⟩
  by_cases small : T.card ≤ (10000000*((h₀+1)*(d*b)))
  · exact ⟨F u,Subset.rfl,(size u).trans (Nat.le_succ _),T,small,fun _ _ hp => hp.1⟩
  have t : T ⊆ E := filter_subset _ _
  let D := fun v => insert (c u v) (F u)
  have fs (v) : (D v).card ≤ h₀+1 := (card_insert_le ..).trans (Nat.add_le_add_right (size u) _)
  have lt := a.rest t
  have rt := g.rest t
  have diag : Few (T ×ˢ T) (fun z => x z.1 = y z.2) (T.card*d) :=
    rows fun i _ => ⟨_,rt.cap (x i),fun _ m e => mem_filter.mpr ⟨m,e.symm⟩⟩
  have cost := diag.add (((cg.rest t) D fs).add ((ca.rest t) D fs).swap)
  have cut : T.card*d + (10000000000000*((h₀+1)*(d*b))^2+10000000000000*((h₀+1)*(d*b))^2) ≤ (10000000*((h₀+1)*(d*b)))*(10000000*((h₀+1)*(d*b))) := by
    linarith only [Nat.mul_le_mul_right d ((card_le_card t).trans lim),
      Nat.mul_le_mul_left ((h₀+1)*d*d*b) H.pos,
      Nat.zero_le ((h₀+1)*(d*b)^2),Nat.zero_le (h₀*(h₀+1)*(d*b)^2)]
  obtain ⟨i,hi,cheap⟩ := byRow (cost.weaken cut) (lt_of_not_ge small)
  refine ⟨D (x i),subset_insert ..,fs _,?_⟩
  obtain ⟨W,w,cover⟩ := cheap
  refine ⟨W,w,?_⟩
  rintro j _ ⟨tj,out⟩
  apply cover j tj
  obtain ⟨ei,ux,_,nx,_,ex⟩ := mem_filter.mp hi
  obtain ⟨ej,_,uy,_,ny,ey⟩ := mem_filter.mp tj
  by_cases xy : x i=y j
  · exact .inl xy
  by_cases l : c (x i) (y j) ∈ D (y i)
  · exact .inr (.inl ⟨xy,l⟩)
  by_cases r : c (y j) (x i) ∈ D (x j)
  · exact .inr (.inr ⟨Ne.symm xy,r⟩)
  have f : c u (x i) ≠ c (x i) (y j) := fun eq => l (mem_insert.mpr (.inl (eq.symm.trans ex)))
  have f' : c u (y j) ≠ c (x i) (y j) := fun eq => r (mem_insert.mpr (.inl
    ((H.sym ..).trans (eq.symm.trans ey.symm))))
  exact (out (mem_insert.mpr (.inl (h.eq hu (a.sub _ ei) (g.sub _ ej) (root i ei)
    nx ny (fun k => l (mem_insert_of_mem k)) ux uy xy f f').symm))).elim

end Rainbow.Long
end

/- Compare.lean -/
section
open Finset
namespace Rainbow.Long
open Nested
variable {I V C : Type*} [DecidableEq V] [DecidableEq C]
  {E : Finset I} {x y : I → V} {S T R : Finset V} {B D : Finset C}
  {c : V → V → C} {F : V → Finset C} {r : V → ℕ} {b A d q L t h₀ : ℕ}
def Test (flag : Prop) (c : V → V → C) (F : V → Finset C) (x y w : V) :=
  (¬Hit c F w x ∧ ¬Hit c F w y) ∨
  (x=w ∨ (c x w ∈ F x ∧ c x w ∈ F w)) ∨
  (y=w ∨ (c y w ∈ F y ∧ c y w ∈ F w)) ∨
  (flag ∧ y≠w ∧ c y w ∈ F x) ∨
  (x≠w ∧ c x w = c x y) ∨ (y≠w ∧ c y w = c x y)

lemma compareAt {flag : Prop} (H : Caps c S B b A) (a : MapCap E x S d) (g : MapCap E y S d)
    (edge : ∀ i ∈ E, c (x i) (y i) ∈ B)
    (size : ∀ v, (F v).card ≤ (h₀+1))
    (obs : ∀ w ∈ S, Few E (fun i => ¬Hit c F w (x i) ∧ ¬Hit c F w (y i)) (11000000*((h₀+1)*(d*b))))
    (bd : b ≤ d) (ca : Cheap h₀ c E x y (d*b))
    (w : I → V) (h : MapCap E w S d) (he : flag → w=x) :
    Few (E ×ˢ E) (fun z => Test flag c F (x z.1) (y z.1) (w z.2))
      (12000000*E.card*((h₀+1)*(d*b))+10000000000000*((h₀+1)*(d*b))^2) := by
  classical
  have bp := H.pos
  have dp := bp.trans bd
  have mu {v} (e : MapCap E v S d) :=
    mutualCost H e h F size (show 0 < d*b by positivity)
      (r:=2*(d*b)) (by linarith only [Nat.mul_le_mul_left (2*d*d) H.sq])
  have first : Few (E ×ˢ E) (fun z => ¬Hit c F (w z.1) (x z.2) ∧ ¬Hit c F (w z.1) (y z.2))
      (E.card*(11000000*((h₀+1)*(d*b)))) := rows fun i hi => obs _ (h.sub i hi)
  have rep (v : I → V) (l : MapCap E v S d) :
      Few (E ×ˢ E) (fun z => v z.1 ≠ w z.2 ∧ c (v z.1) (w z.2) = c (x z.1) (y z.1)) (E.card*(b*d)) := by
    apply rows
    intro i hi
    let N := nbr c S {c (x i) (y i)} (v i)
    have small : N.card ≤ b := degree_bound H.sym (l.sub _ hi) (H.small _ (edge i hi))
    refine ⟨N.biUnion fun u => E.filter fun j => w j = u,
      (card_biUnion_le_card_mul _ _ d (fun u _ => h.cap u)).trans (Nat.mul_le_mul_right _ small),?_⟩
    rintro j hj ⟨n,e⟩
    exact mem_biUnion.mpr ⟨_,mem_nbr.mpr ⟨h.sub _ hj,n,mem_singleton.mpr e⟩,mem_filter.mpr ⟨hj,rfl⟩⟩
  have ch : Few (E ×ˢ E) (fun z => flag ∧ y z.1 ≠ w z.2 ∧ c (y z.1) (w z.2) ∈ F (x z.1))
      (10000000000000*((h₀+1)*(d*b))^2) := by
    apply (ca F size).imp
    rintro i _ ⟨fl,a⟩
    rwa [he fl] at a
  exact (first.swap.add ((mu a).add ((mu g).add (ch.add
    ((rep x a).add (rep y g)))))).weaken (by
      linarith only [Nat.mul_le_mul_left (E.card*d) bp,Nat.zero_le (E.card*d*b),Nat.zero_le (E.card*h₀*d*b)])

omit [DecidableEq V] [DecidableEq C] in
lemma excluded {a p w z : V} (sc : ∀ u v, c u v = c v u) (h : Gate c S r F)
    (as' : a ∈ S) (ps : p ∈ S) (ws : w ∈ S) (ap : a ≠ p)
    (same : r a ≤ r w) (free : c a p ∉ F a)
    (l : ¬Test True c F a p w) (r1 : ¬Test False c F a p z)
    (k : ¬Test True c F w z a) (m : ¬Test False c F w z p) :
    c a w ∈ F a := by
  unfold Test Hit at l r1 k m
  simp only [not_or] at l r1 k m
  by_contra un
  have aw := l.2.1.1
  have pw := l.2.2.1.1
  have i : c w p ∉ F a := by rw [sc w p];exact fun e => l.2.2.2.1 ⟨trivial,pw,e⟩
  have eq : c a w = c w p := by
    by_contra n
    exact l.2.2.2.2.1 ⟨aw,h.eq as' ws ps same un free i aw ap
      (Ne.symm pw) n (by rw [sc w p];exact fun e => l.2.2.2.2.2 ⟨pw,e.symm⟩)⟩
  have atw : c a w ∈ F w := by
    by_contra bad
    exact l.1 ⟨⟨Ne.symm aw,by rwa [sc w a]⟩,⟨Ne.symm pw,by rwa [← eq]⟩⟩
  have atp : c p w ∉ F p := by
    rw [sc p w,← eq]
    intro bad
    exact l.2.2.1.2 (by rw [sc p w,← eq];exact ⟨bad,atw⟩)
  have az : c a z ∈ F a := of_not_not (fun n => k.1 ⟨⟨aw,un⟩,⟨r1.2.1.1,n⟩⟩)
  have pz : c p z ∈ F p := of_not_not (fun n => m.1 ⟨⟨pw,atp⟩,⟨r1.2.2.1.1,n⟩⟩)
  exact r1.1 ⟨⟨Ne.symm r1.2.1.1,by rw [sc z a];exact fun e => r1.2.1.2 ⟨az,e⟩⟩,
    ⟨Ne.symm r1.2.2.1.1,by rw [sc z p];exact fun e => r1.2.2.1.2 ⟨pz,e⟩⟩⟩

end Rainbow.Long
end

/- Direct.lean -/
section
open Finset
namespace Rainbow.Long
open Nested
variable {I V C : Type*} [DecidableEq V] [DecidableEq C]
  {E : Finset I} {x y : I → V} {S T R : Finset V} {B D : Finset C}
  {c : V → V → C} {F : V → Finset C} {r : V → ℕ} {b A d q L t h₀ : ℕ}
lemma direct (H : Caps c S B b A) (a : MapCap E x S d) (g : MapCap E y S d)
    (edge : ∀ i ∈ E, x i ≠ y i ∧ c (x i) (y i) ∈ B)
    (h : Gate c S r F) (size : ∀ v, (F v).card ≤ (h₀+1))
    (obs : ∀ w ∈ S, Few E (fun i => ¬Hit c F w (x i) ∧ ¬Hit c F w (y i)) (11000000*((h₀+1)*(d*b))))
    (bd : b ≤ d) (ca : Cheap h₀ c E x y (d*b))
    (T : Finset I) (t : T ⊆ E)
    (same : ∀ i ∈ T, ∀ j ∈ T, r (x i) ≤ r (x j))
    (free : ∀ i ∈ T, c (x i) (y i) ∉ F (x i)) :
    T.card ≤ 100000000*((h₀+1)*(d*b)) := by
  have ob (w) (hw : w ∈ S) : Few T (fun i => ¬Hit c F w (x i) ∧ ¬Hit c F w (y i)) (11000000*((h₀+1)*(d*b))) := by
    obtain ⟨X,u,k⟩ := obs w hw
    exact ⟨X,u,fun i e => k i (t e)⟩
  have z {flag : Prop} := compareAt (flag:=flag) H (a.rest t) (g.rest t) (fun i e => (edge i (t e)).2) size ob bd (ca.rest t)
  have cost := (z (flag:=True) x (a.rest t) (fun _ => rfl)).add (z (flag:=False) y (g.rest t) False.elim)
  have all := (cost.add cost.swap).bound (by
    rintro ⟨i,j⟩ p
    obtain ⟨u,v⟩ := mem_product.mp p
    by_contra! bad
    simp only [not_or] at bad
    have e := excluded H.sym h (a.sub _ (t u)) (g.sub _ (t u)) (a.sub _ (t v))
      (edge _ (t u)).1 (same _ u _ v) (free _ u) bad.1.1 bad.1.2 bad.2.1 bad.2.2
    have f := excluded H.sym h (a.sub _ (t v)) (g.sub _ (t v)) (a.sub _ (t u))
      (edge _ (t v)).1 (same _ v _ u) (free _ v) bad.2.1 bad.2.2 bad.1.1 bad.1.2
    exact bad.1.1 (.inr (.inl (.inr ⟨e,(H.sym ..) ▸ f⟩))))
  rw [card_product] at all
  by_contra! big
  have pos : 0 < (h₀+1)*(d*b) := Nat.mul_pos (by omega) (Nat.mul_pos (H.pos.trans bd) H.pos)
  linarith only [all,Nat.zero_le (((h₀+1)*(d*b))^2),Nat.mul_lt_mul_of_pos_right big pos,
    Nat.mul_lt_mul_of_pos_left big (by omega : 0 < T.card)]


set_option maxHeartbeats 900000 in
lemma fixedRanks (H : Caps c S B b A) (ax : MapCap E x S d) (ay : MapCap E y S d)
    (inj : Set.InjOn (fun i => (x i,y i)) ↑E)
    (edge : ∀ i ∈ E, x i ≠ y i ∧ c (x i) (y i) ∈ B)
    (h : Gate c S r F) (size : ∀ v, (F v).card ≤ h₀)
    (row : ∀ v ∈ S, (nbr c S B v).card ≤ d)
    (bd : b ≤ d) (tp : 0 < t) (lim : S.card*A*t ≤ (d*b)^2) (bal : A*d ≤ t*(d*b))
    (sq : ∃ p : ℕ, b ≤ p ∧ p^2 ≤ d*b ∧ S.card^2*b ≤ p^4)
    (top : ∀ u ∈ S, ∀ i ∈ E, r u ≤ r (x i))
    (same : ∀ i ∈ E, ∀ j ∈ E, r (y i) ≤ r (y j)) :
    E.card ≤ 10000000000*((h₀+1)*(d*b)) := by
  classical
  by_contra! big
  obtain ⟨U,u,us⟩ := exists_subset_card_eq big.le
  obtain ⟨G,g,gs,cg⟩ := thin (h₀:=h₀) H (ax.rest u) (ay.rest u) (inj.mono u) tp lim bal us.le
  have ge := g.trans u
  obtain ⟨P,p,ps,cy⟩ := thin (h₀:=h₀) H (ay.rest ge) (ax.rest ge)
    (fun _ a _ e l => inj (ge a) (ge e) (congrArg Prod.swap l)) tp lim bal
    ((card_le_card g).trans us.le)
  have pe := p.trans ge
  have cx := cg.rest p
  have count := (card_le_card (p.trans g)).trans us.le
  have ab : A ≤ d*b := H.sq.trans (by rw [pow_two];exact Nat.mul_le_mul_right b bd)
  have obs (w : V) : ∃ Z : Finset C, F w ⊆ Z ∧ Z.card ≤ (h₀+1) ∧ (w ∈ S →
      Few P (fun i => w ≠ x i ∧ w ≠ y i ∧ c w (x i) ∉ Z ∧ c w (y i) ∉ Z) (11000000*((h₀+1)*(d*b)))) := by
    by_cases ws : w ∈ S
    · obtain ⟨Z,l,k,bound⟩ := scan H (ax.rest pe) (ay.rest pe) (inj.mono pe)
        (fun _ m => edge _ (pe m)) h size cx cy count w ws (fun _ m => top _ ws _ (pe m)) (row w ws)
      exact ⟨Z,l,k,fun _ => bound.weaken (by linarith only [Nat.mul_le_mul_left h₀ ab,Nat.zero_le (h₀*d*b),Nat.zero_le (d*b)])⟩
    exact ⟨F w,Subset.rfl,(size w).trans (Nat.le_succ _),fun hw => (ws hw).elim⟩
  choose D subD ds each using obs
  have gate : Gate c S r D := fun v hv w hw z hz l blade =>
    (h v hv w hw z hz l blade).imp (fun e => subD v e)
      (fun e => e.imp (fun a => subD v a) (fun a => subD v a))
  have hit (w) (hw : w ∈ S) : Few P (fun i => ¬Hit c D w (x i) ∧ ¬Hit c D w (y i)) (11000000*((h₀+1)*(d*b))) := by
    apply (each w hw).imp
    simp only [Hit,not_or,ne_eq]
    tauto
  let L := P.filter fun i => c (x i) (y i) ∉ D (x i)
  let R := P.filter fun i => c (y i) (x i) ∉ D (y i)
  let Q := P.filter fun i => c (x i) (y i) ∈ D (x i) ∧ c (x i) (y i) ∈ D (y i)
  have l : L.card ≤ 100000000*((h₀+1)*(d*b)) := direct H (ax.rest pe) (ay.rest pe)
    (fun _ m => edge _ (pe m)) gate ds hit bd cx L (filter_subset _ _)
    (fun _ m _ n => top _ (ax.sub _ (pe (mem_filter.mp m).1)) _ (pe (mem_filter.mp n).1))
    (fun _ e => (mem_filter.mp e).2)
  have rr := direct H (ay.rest pe) (ax.rest pe)
    (fun i e => ⟨(edge _ (pe e)).1.symm,by rw [H.sym];exact (edge _ (pe e)).2⟩) gate ds
    (fun w hw => (hit w hw).imp (fun _ _ e => e.symm)) bd cy R (filter_subset _ _)
    (fun _ m _ n => same _ (pe (mem_filter.mp m).1) _ (pe (mem_filter.mp n).1))
    (fun _ e => (mem_filter.mp e).2)
  obtain ⟨p0,b0,bb0,sq0⟩ := sq
  have H0 : Caps c S B p0 A := ⟨H.sym,H.pos.trans b0,H.sq.trans (Nat.pow_le_pow_left b0 2),H.all,
    fun i hi => (H.small i hi).trans (Nat.mul_le_mul_left _ b0)⟩
  have qq : Q.card ≤ 4*(h₀+1)*p0^2 := by
    apply le_trans _ (double_bound H0 ds H.small sq0)
    apply card_le_card_of_injOn (fun i => (x i,y i)) _ (inj.mono ((filter_subset _ P).trans pe))
    intro i hi
    obtain ⟨m,a⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_pairs.mpr ⟨ax.sub _ (pe m),ay.sub _ (pe m),edge _ (pe m)⟩,a⟩
  have incl : P ⊆ L ∪ R ∪ Q := by
    intro i hi
    by_cases j : c (x i) (y i) ∈ D (x i)
    · by_cases k : c (x i) (y i) ∈ D (y i)
      · exact mem_union_right _ (mem_filter.mpr ⟨hi,j,k⟩)
      rw [H.sym] at k
      exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hi,k⟩))
    exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hi,j⟩))
  have bp : 0 < d*b := Nat.mul_pos (H.pos.trans bd) H.pos
  have bb : b^2 ≤ d*b := by rw [pow_two];gcongr
  have q1 := card_le_card incl
  have q2 := card_union_le (L ∪ R) Q
  have q3 := card_union_le L R
  have yb := Nat.mul_le_mul_left (4*(h₀+1)) bb0
  have zz := show 0 < (h₀+1)*(d*b) from by positivity
  linarith only [gs,ps,us,l,rr,qq,q1,q2,q3,yb,zz]

end Rainbow.Long
end

/- Dense.lean -/
section
open Finset
namespace Rainbow.Long
open Nested
variable {I V C : Type*} [DecidableEq V] [DecidableEq C]
  {E : Finset I} {x y : I → V} {S T R : Finset V} {B D : Finset C}
  {c : V → V → C} {F : V → Finset C} {r : V → ℕ} {b A d q L t h₀ : ℕ}

omit [DecidableEq V] [DecidableEq C] in
lemma Gate.cut (h : Gate c S r F) (s : T ⊆ S) : Gate c T r F := by
  intro u hu v hv z hz le b
  exact h u (s hu) v (s hv) z (s hz) le
    ⟨s b.left,s b.right,b.vl,b.vr,b.lr,b.spokes,b.first,b.second⟩

lemma blockCost {E : Finset (V × V)} (H : Caps c S B b A)
    (sub : E ⊆ pairs c S B) (h : Gate c S r F) (size : ∀ v, (F v).card ≤ h₀)
    (row : ∀ v ∈ S, (nbr c S B v).card ≤ d)
    (bd : b ≤ d) (tp : 0 < t) (lim : S.card*A*t ≤ (d*b)^2) (bal : A*d ≤ t*(d*b))
    (sq : ∃ p : ℕ, b ≤ p ∧ p^2 ≤ d*b ∧ S.card^2*b ≤ p^4)
    (top : ∀ u ∈ S, ∀ i ∈ E, r u ≤ r i.1)
    (same : ∀ i ∈ E, ∀ j ∈ E, r i.2 ≤ r j.2) :
    E.card ≤ 10000000000*((h₀+1)*(d*b)) := by
  have p (i) (hi : i ∈ E) := mem_pairs.mp (sub hi)
  have ax : MapCap E Prod.fst S d := by
    refine ⟨fun i hi => (p i hi).1,fun v => ?_⟩
    by_cases hv : v ∈ S
    · apply le_trans _ (row v hv)
      apply card_le_card_of_injOn Prod.snd
      · rintro ⟨l,m⟩ e
        obtain ⟨ee,g⟩ := mem_filter.mp e
        change l=v at g
        subst l
        exact mem_nbr.mpr (p _ ee).2
      exact fun _ h1 _ h2 e => Prod.ext ((mem_filter.mp h1).2.trans (mem_filter.mp h2).2.symm) e
    apply le_trans _ (Nat.zero_le d)
    apply (card_eq_zero.mpr _).le
    apply subset_empty.mp
    intro i hi
    obtain ⟨e,f⟩ := mem_filter.mp hi
    exact (hv (f ▸ (p i e).1)).elim
  have ay : MapCap E Prod.snd S d := by
    refine ⟨fun i hi => (p i hi).2.1,fun v => ?_⟩
    by_cases hv : v ∈ S
    · apply le_trans _ (row v hv)
      apply card_le_card_of_injOn Prod.fst
      · rintro ⟨l,m⟩ e
        obtain ⟨ee,g⟩ := mem_filter.mp e
        change m=v at g
        subst m
        obtain ⟨l',_,n,b'⟩ := p _ ee
        exact mem_nbr.mpr ⟨l',n.symm,by rw [H.sym];exact b'⟩
      exact fun _ h1 _ h2 e => Prod.ext e ((mem_filter.mp h1).2.trans (mem_filter.mp h2).2.symm)
    apply le_trans _ (Nat.zero_le d)
    apply (card_eq_zero.mpr _).le
    apply subset_empty.mp
    intro i hi
    obtain ⟨e,f⟩ := mem_filter.mp hi
    exact (hv (f ▸ (p i e).2.1)).elim
  exact fixedRanks H ax ay (fun _ _ _ _ e => e) (fun _ m => (p _ m).2.2)
    h size row bd tp lim bal sq top same

theorem bounded (H : Caps c S B b A) (h : Gate c S r F)
    (rk : ∀ v ∈ S, r v < h₀) (size : ∀ v, (F v).card ≤ h₀)
    (row : ∀ v ∈ S, (nbr c S B v).card ≤ d)
    (bd : b ≤ d) (tp : 0 < t) (lim : S.card*A*t ≤ (d*b)^2) (bal : A*d ≤ t*(d*b))
    (sq : ∃ p : ℕ, b ≤ p ∧ p^2 ≤ d*b ∧ S.card^2*b ≤ p^4) :
    mass c S B ≤ 2*(h₀*h₀)*(10000000000*((h₀+1)*(d*b))) := by
  let U := fun i => S.filter fun v => r v ≤ i
  let E := fun p : ℕ × ℕ => (pairs c (U p.1) B).filter fun e => r e.1 = p.1 ∧ r e.2 = p.2
  let G := (range h₀ ×ˢ range h₀).biUnion E
  have price : G.card ≤ (h₀*h₀)*(10000000000*((h₀+1)*(d*b))) := by
    have len : (range h₀ ×ˢ range h₀).card = h₀*h₀ := by simp
    rw [← len]
    apply card_biUnion_le_card_mul
    intro p _
    have sub : U p.1 ⊆ S := filter_subset _ _
    have m := card_le_card sub
    obtain ⟨e,be,ec,l⟩ := sq
    apply blockCost (H.sub sub Subset.rfl) (filter_subset _ _) (h.cut sub) size
      (fun v hv => (card_le_card (filter_subset_filter _ sub)).trans (row v (sub hv)))
      bd tp (le_trans (by gcongr) lim) bal ⟨e,be,ec,le_trans (by gcongr) l⟩
    · intro u hu i hi
      exact (mem_filter.mp hu).2.trans_eq (mem_filter.mp hi).2.1.symm
    intro i hi j hj
    exact ((mem_filter.mp hi).2.2.trans (mem_filter.mp hj).2.2.symm).le
  have good (u v) (hu : u ∈ S) (hv : v ∈ S) (ne : u ≠ v)
      (col : c u v ∈ B) (le : r v ≤ r u) : (u,v) ∈ G :=
    mem_biUnion.mpr ⟨(r u,r v),mem_product.mpr ⟨mem_range.mpr (rk _ hu),mem_range.mpr (rk _ hv)⟩,
      mem_filter.mpr ⟨mem_pairs.mpr ⟨mem_filter.mpr ⟨hu,le_rfl⟩,mem_filter.mpr ⟨hv,le⟩,ne,col⟩,rfl,rfl⟩⟩
  have sub : pairs c S B ⊆ G ∪ G.image Prod.swap := by
    rintro ⟨u,v⟩ hp
    obtain ⟨hu,hv,ne,col⟩ := mem_pairs.mp hp
    rcases le_total (r u) (r v) with l|l
    · exact mem_union_right _ (mem_image.mpr ⟨_,good v u hv hu ne.symm (by rwa [H.sym]) l,rfl⟩)
    exact mem_union_left _ (good u v hu hv ne col l)
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    ((Nat.add_le_add price (card_image_le.trans price)).trans (by ring_nf;exact le_rfl)))

end Rainbow.Long
end

/- Depth.lean -/
section
open Finset
namespace Rainbow.Long
open Nested
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T X Y Z : Finset V} {B D F : Finset C} {c : V → V → C}
  {v w y z x : V} {b A d q a t : ℕ}

variable {n m h : ℕ} {P Q : Finset C} {i j : C}
lemma push (p : Run c S n v w T P) (g : Supply c S w m h)
    (tn : T.card + X.card ≤ h) (pn : P.card + F.card ≤ h)
    (tx : Disjoint T X) (pf : Disjoint P F) :
    ∃ z, Clear c S (n+m) v z X F := by
  obtain ⟨z,q⟩ := g (T.erase w ∪ X) (P ∪ F)
    ((card_union_le ..).trans ((Nat.add_le_add_right (card_erase_le ..) _).trans tn))
    ((card_union_le ..).trans pn) (by simp [disjoint_left.mp tx p.ends.2])
  exact ⟨z,Clear.join p q tx pf⟩

end Rainbow.Long
end

/- Tiles.lean -/
section
open Finset
namespace Rainbow.Long
open Nested
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T X Y Z : Finset V} {B D F : Finset C} {c : V → V → C}
  {v w y z x : V} {b A d q a t : ℕ}

variable {i : C}

lemma shade (H : Caps c S B b A) (hv : v ∈ S) (sub : Y ⊆ nbr c S B v)
    (F : Finset C) : Few Y (fun y => c v y ∈ F) (F.card*b) := by
  refine ⟨(F ∩ B).biUnion fun i => nbr c S {i} v,
    (card_biUnion_le_card_mul _ _ b fun j hj =>
      degree_bound H.sym hv (H.small _ (mem_inter.mp hj).2)).trans
       (Nat.mul_le_mul_right _ (card_le_card inter_subset_left)),?_⟩
  intro y hy p
  obtain ⟨ys,ne,e⟩ := mem_nbr.mp (sub hy)
  exact mem_biUnion.mpr ⟨_,mem_inter.mpr ⟨p,e⟩,mem_nbr.mpr ⟨ys,ne,mem_singleton_self _⟩⟩

lemma leaf (hv : v ∈ S) (sub : y ∈ nbr c S D v)
    (fin : FinishAt c (nbr c S D v) v (q+10) y)
    (u : X.card ≤ q+9) (f : F.card ≤ q+9)
    (v0 : v ∉ X) (y0 : y ∉ X) (out : c v y ∉ F) : Clear c S 1 v y X F := by
  obtain ⟨z,hz,ne,l,r,p⟩ := fin (insert y X) (insert (c v y) F)
    ((card_insert_le ..).trans (by omega)) ((card_insert_le ..).trans (by omega))
  obtain ⟨zs,vz,_⟩ := mem_nbr.mp hz
  obtain ⟨ys,vy,_⟩ := mem_nbr.mp sub
  simp only [mem_insert,not_or] at ne l r
  exact clearOne hv ⟨ys,zs,vy,vz,Ne.symm ne.1,Ne.symm r.1,Ne.symm l.1,p.symm⟩ v0 y0 ne.2 ⟨out,r.2,l.2⟩

lemma firm (H : Caps c S B b A) (hv : v ∈ S) (wide : 1000*(q+1)*b < (nbr c S B v).card) :
    Supply c S v 1 q := by
  classical
  intro U F u f v0
  let N := nbr c S B v
  let P := N.filter fun y => ¬ FinishAt c N v (q+10) y
  have price : P.card ≤ 1+2*((q+10)+(q+10)*b+b)+2*(q+10)*b :=
    bridge_bad H hv (filter_subset _ _) (fun _ p => (mem_filter.mp p).2)
  obtain ⟨Q,cost,e⟩ := shade H hv (Subset.refl N) F
  obtain ⟨y,hy,out⟩ := not_subset.mp (show ¬ N ⊆ P ∪ Q ∪ U from by
    intro l
    have := card_le_card l
    have := card_union_le (P ∪ Q) U
    have := card_union_le P Q
    have := Nat.mul_le_mul_right b f
    have := H.pos
    change 1000*(q+1)*b < N.card at wide
    linarith only [wide,this,card_le_card l,card_union_le (P ∪ Q) U,card_union_le P Q,price,cost,Nat.mul_le_mul_right b f,u,Nat.mul_le_mul_left q H.pos,Nat.zero_le (q*b)])
  simp only [mem_union,not_or] at out
  exact ⟨y,leaf (q:=q) hv hy (of_not_not (fun j => out.1.1 (mem_filter.mpr ⟨hy,j⟩)))
    (by omega) (by omega) v0 out.2 (fun j => out.1.2 (e y hy j))⟩

lemma twoSteps (sc : ∀ u v, c u v = c v u)
    (hv : v ∈ S) (hw : w ∈ S) (sub : y ∈ nbr c S D v)
    (fin : FinishAt c (nbr c S D v) v (q+10) y) (vw : v ≠ w)
    (u : X.card ≤ q) (f : F.card ≤ q)
    (v0 : v ∉ X) (w0 : w ∉ X) (y0 : y ∉ X) (z0 : z ∉ X)
    (b : Blade c S w (y,z)) (clean : Avoid c w y z F) (vz : v ≠ z)
    (out : c v y ∉ F) (l : c v y ≠ c w y) (g : c v y ≠ c w z) (t : c v y ≠ c y z) :
    Clear c S 2 v w X F := by
  have p := single hw b
  let T : Finset V := insert w (insert z {y})
  let P := ink c w y z
  have tc : T.card ≤ 3 := ChainRate.three_colours ..
  have pc : P.card ≤ 3 := ChainRate.three_colours ..
  have a : Disjoint T X := by simp [T,w0,z0,y0]
  have k : Disjoint P F := by simpa [P,ink,Avoid] using clean
  have s := leaf (q:=q) hv sub fin (X:=T.erase y ∪ X) (F:=P ∪ F)
    ((card_union_le ..).trans ((Nat.add_le_add_right (card_erase_le ..) _).trans (by omega)))
    ((card_union_le ..).trans (by omega)) (by simp [T,vw,vz,(mem_nbr.mp sub).2.1,v0])
    (by simp [y0]) (by simp [P,ink,out,l,g,t])
  exact (Clear.join p (s.reverse sc) a k).reverse sc

end Rainbow.Long
end

/- Window.lean -/
section
open Finset
namespace Rainbow.Long
open Nested
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T X Y Z : Finset V} {B D F : Finset C} {c : V → V → C}
  {v w y z x : V} {b A d q a t : ℕ}

variable {i : C}

def SparseSide (c : V → V → C) (S Y : Finset V) (B : Finset C) (w : V) (b d : ℕ) :=
  b ≤ d ∨ ∀ y ∈ Y, 4*(nbr c S B y).card ≤ (nbr c S B w).card

lemma SparseSide.cut (h : SparseSide c S Y B w b d) (s : T ⊆ Y) :
    SparseSide c S T B w b d :=
  h.imp_right fun f _ m => f _ (s m)

noncomputable def width (q : ℕ) := 10000*(q+1)
noncomputable def block (q : ℕ) := 1000000*(q+1)^2

lemma reflected (H : Caps c S B b A) (ys : Y ⊆ S) (p : SparseSide c S Y B w b d)
    (large : width q*d < Y.card) :
    Few (Y ×ˢ nbr c S B w) (fun a => a.1 ≠ a.2 ∧ c a.1 a.2 = c w a.2)
      ((Y.card*(nbr c S B w).card)/4) := by
  let Z := nbr c S B w
  rcases p with l|s
  · have e : Few (Z ×ˢ Y) (fun a => a.2 ≠ a.1 ∧ c a.2 a.1 = c w a.1) (Z.card*b) := by
      apply rows
      intro z hz
      obtain ⟨zs,_,col⟩ := mem_nbr.mp hz
      refine ⟨_,degree_bound H.sym zs (H.small _ col),?_⟩
      exact fun y hy a => mem_nbr.mpr ⟨ys hy,a.1.symm,mem_singleton.mpr ((H.sym ..).trans a.2)⟩
    apply e.swap.weaken
    apply (Nat.le_div_iff_mul_le (by decide : 0<4)).mpr
    change Z.card*b*4 ≤ Y.card*Z.card
    linarith only [Nat.mul_le_mul_left Z.card (by unfold width at large; linarith [Nat.zero_le (q*d)] : 4*b ≤ Y.card)]
  have e : Few (Y ×ˢ Z) (fun a => a.1 ≠ a.2 ∧ c a.1 a.2 = c w a.2) (Y.card*(Z.card/4)) := by
    apply rows
    intro y hy
    refine ⟨nbr c S B y,(Nat.le_div_iff_mul_le (by decide : 0<4)).mpr (by rw [mul_comm];exact s y hy),?_⟩
    exact fun z hz a => mem_nbr.mpr ⟨(mem_nbr.mp hz).1,a.1,by rw [a.2];exact (mem_nbr.mp hz).2.2⟩
  apply e.weaken
  rw [Nat.le_div_iff_mul_le (by decide : 0<4),mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)

set_option maxHeartbeats 850000 in
lemma window (H : Caps c S B b A) (K : Caps c S D d A)
    (hv : v ∈ S) (hw : w ∈ S) (vw : v ≠ w)
    (wide : width q*b < (nbr c S B w).card)
    (sub : Y ⊆ nbr c S D v) (fin : ∀ y ∈ Y, FinishAt c (nbr c S D v) v (q+10) y)
    (fixed : ∀ y ∈ Y, w ≠ y ∧ c w y = i ∧ c v y ≠ i)
    (side : SparseSide c S Y B w b d) (db : d ≤ b)
    (large : width q*d < Y.card) : Port q c S v w i := by
  classical
  refine ⟨vw,?_⟩
  intro U F u f v0 w0 i0
  let Z := nbr c S B w
  have ys : Y ⊆ S := fun _ m => (mem_nbr.mp (sub m)).1
  have zs : Z ⊆ S := filter_subset _ _
  have ref := reflected H ys side large
  have dp := K.pos
  have bp := H.pos
  change width q*b < Z.card at wide
  have lc : Few (Y ×ˢ Z) (fun p => p.2 ∈ U ∨ p.2 = p.1 ∨ p.2 = v ∨
      c w p.2 ∈ insert i (insert (c v p.1) F) ∨
      (p.1 ≠ p.2 ∧ c p.1 p.2 = c v p.1)) (Y.card*((2*q+5)*b)) := by
    apply rows
    intro y hy
    have a : Few Z (fun z => z ∈ U) U.card := ⟨U,le_rfl,fun _ _ e => e⟩
    have l : Few Z (fun z => z=y) 1 := ⟨{y},by simp,fun _ _ => mem_singleton.mpr⟩
    have k : Few Z (fun z => z=v) 1 := ⟨{v},by simp,fun _ _ => mem_singleton.mpr⟩
    have m := shade H hw (Subset.refl Z) (insert i (insert (c v y) F))
    have r : Few Z (fun z => y ≠ z ∧ c y z = c v y) d :=
      ⟨_,degree_bound K.sym (ys hy) (K.small _ (mem_nbr.mp (sub hy)).2.2),
       fun z hz e => mem_nbr.mpr ⟨zs hz,e.1,mem_singleton.mpr e.2⟩⟩
    have len : (insert i (insert (c v y) F)).card ≤ q+2 :=
      (card_insert_le ..).trans (by have := card_insert_le (c v y) F;omega)
    exact (a.add (l.add (k.add (m.add r)))).weaken (by linarith only [u,bp,db,Nat.mul_le_mul_left q bp,Nat.mul_le_mul_right b len])
  have rc : Few (Z ×ˢ Y) (fun p => p.2 ∈ U ∨ c v p.2 ∈ F) (Z.card*(2*q*d)) := by
    apply rows
    intro _ _
    have a : Few Y (fun y => y ∈ U) U.card := ⟨U,le_rfl,fun _ _ e => e⟩
    exact (a.add (shade K hv sub F)).weaken (by linarith only [u,Nat.mul_le_mul_left q dp,Nat.mul_le_mul_right d f])
  have cc : Few (Y ×ˢ Z) (fun p => p.1 ≠ p.2 ∧ c p.1 p.2 ∈ insert i F) ((q+1)*(2*A)) :=
    ⟨_,(mass_bound c S (insert i F) A (fun j _ => H.all j)).trans
      (Nat.mul_le_mul_right _ ((card_insert_le ..).trans (by omega))),
      fun p m e => mem_pairs.mpr ⟨ys (mem_product.mp m).1,zs (mem_product.mp m).2,e⟩⟩
  refine ⟨2,.inr rfl,?_⟩
  by_contra fail
  have z := (((lc.add rc.swap).add cc).add ref).bound (by
    rintro ⟨y,z⟩ m
    obtain ⟨hy,hz⟩ := mem_product.mp m
    by_contra bad
    simp only [not_or,mem_insert] at bad
    obtain ⟨⟨⟨⟨zu,zy,zv,⟨wi,wy',wf⟩,yzv⟩,yu,yf⟩,yzf⟩,rep⟩ := bad
    have yz := Ne.symm zy
    obtain ⟨wy,eq,ne⟩ := fixed _ hy
    have diff : c y z ≠ i := fun e => yzf ⟨yz,.inl e⟩
    have h : c w z ≠ c y z := fun e => rep ⟨yz,e.symm⟩
    exact fail (twoSteps (q:=q) H.sym hv hw (sub hy) (fin _ hy) vw u f v0 w0 yu zu
      ⟨ys hy,zs hz,wy,(mem_nbr.mp hz).2.1,yz,by rw [eq];exact Ne.symm wi,by rw [eq];exact diff.symm,h⟩
      ⟨by rwa [eq],wf,fun e => yzf ⟨yz,.inr e⟩⟩ (Ne.symm zv) yf (by rwa [eq]) (Ne.symm wy')
      (fun e => yzv ⟨yz,e.symm⟩)))
  rw [card_product] at z
  change Y.card*Z.card ≤ _ + (Y.card*Z.card)/4 at z
  have z1 := Nat.mul_le_mul_left Y.card wide.le
  have z2 := Nat.mul_le_mul_right Z.card large.le
  have z3 := Nat.mul_le_mul large.le wide.le
  have z4 := Nat.mul_le_mul (Nat.mul_le_mul_left (q+1) K.sq) (Nat.le_refl 1)
  have z5 := Nat.mul_le_mul_left ((q+1)*d) db
  unfold width at z1 z2 z3
  linarith only [z,z1,z2,z3,Nat.div_mul_le_self (Y.card*Z.card) 4,z4,z5,
    Nat.zero_le (q*Y.card*b),Nat.zero_le (q*Z.card*d),Nat.zero_le (q*(q+1)*d*b),
    Nat.zero_le (q*d*b),Nat.zero_le (Y.card*b),Nat.zero_le (Z.card*d),Nat.mul_pos dp bp]

end Rainbow.Long
end
