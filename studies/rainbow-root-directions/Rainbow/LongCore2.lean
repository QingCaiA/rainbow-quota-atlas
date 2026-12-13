import Rainbow.LongCore1

/- Relay.lean -/
section
open Finset
namespace Rainbow.Long
open Nested
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T X Y Z : Finset V} {B D F : Finset C} {c : V → V → C}
  {v w y z x : V} {b A d q a t : ℕ}


def Fans (q : ℕ) (c : V → V → C) (S : Finset V) (D : Finset C) (v : V) (Y : Finset V) (d : ℕ) :=
  v ∈ S ∧ Y ⊆ nbr c S D v ∧ (∀ y ∈ Y, FinishAt c (nbr c S D v) v (q+10) y) ∧
    3*block q*d < Y.card

lemma fan (K : Caps c S D d A) (hv : v ∈ S) (sub : X ⊆ nbr c S D v)
    (many : 4*block q*d < X.card) : ∃ Y ⊆ X, Fans q c S D v Y d := by
  classical
  let T := X.filter fun y => ¬ FinishAt c (nbr c S D v) v (q+10) y
  have price : T.card ≤ 1+2*((q+10)+(q+10)*d+d)+2*(q+10)*d :=
    bridge_bad K hv ((filter_subset _ _).trans sub) (fun _ p => (mem_filter.mp p).2)
  refine ⟨X \ T,sdiff_subset,hv,sdiff_subset.trans sub,
    fun y hy => of_not_not fun n => (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨(mem_sdiff.mp hy).1,n⟩),?_⟩
  rw [card_sdiff (show T ⊆ X from filter_subset _ _)]
  have := K.pos
  apply Nat.le_sub_of_add_le
  unfold block at many ⊢
  linarith only [many,price,K.pos,Nat.mul_le_mul_left q K.pos,Nat.zero_le (q*d),Nat.zero_le (q^2*d)]

lemma bottleneck (H : Caps c S B b A) (K : Caps c S D d A) (g : Fans q c S D v Y d)
    (hw : w ∈ S) (vw : v ≠ w) (wide : width q*b < (nbr c S B w).card)
    (side : SparseSide c S Y B w b d) (db : d ≤ b)
    (miss : c v w ∉ F) (lock : ∀ i, Port q c S v w i → i ∈ F) :
    Few Y (fun y => ¬(w ≠ y ∧ (c w y = c v y ∨ c w y ∈ F))) (block q*d) := by
  classical
  obtain ⟨hv,sub,fin,_⟩ := g
  have no : ¬ Port q c S v w (c v w) := fun p => miss (lock _ p)
  unfold Port at no
  have fail := (not_and.mp no) vw
  push_neg at fail
  obtain ⟨U,G,u,f,v0,w0,h,stop⟩ := fail
  let P := insert (c v w) G
  let L := fun i => Y.filter fun y => w ≠ y ∧ c w y = i ∧ c v y ≠ i
  have ps : P.card ≤ (q+1) := (card_insert_le ..).trans (by omega)
  have price : ((P \ F).biUnion L).card ≤ (q+1)*(width q*d) := by
    refine (card_biUnion_le_card_mul _ _ (width q*d) ?_).trans
      (Nat.mul_le_mul_right _ ((card_le_card sdiff_subset).trans ps))
    intro i hi
    by_contra! big
    exact (mem_sdiff.mp hi).2 (lock i (window (q:=q) H K hv hw vw wide
      ((filter_subset _ _).trans sub) (fun _ p => fin _ (mem_filter.mp p).1)
      (fun _ p => (mem_filter.mp p).2) (side.cut (filter_subset _ _)) db big))
  have a : Few Y (fun y => y ∈ U) U.card := ⟨U,le_rfl,fun _ _ e => e⟩
  have l : Few Y (fun y => y ∈ (P \ F).biUnion L) ((q+1)*(width q*d)) :=
    ⟨_,price,fun _ _ e => e⟩
  apply ((a.add (shade K hv sub P)).add l).weaken
    (show U.card+P.card*d+(q+1)*(width q*d) ≤ block q*d by
      unfold block width
      linarith only [u,Nat.mul_le_mul_right d ps,Nat.mul_le_mul_left q K.pos,K.pos,
        Nat.zero_le (q*d),Nat.zero_le (q^2*d)]) |>.imp
  intro y hy bad
  by_cases z : y ∈ U
  · exact .inl (.inl z)
  by_cases r : c v y ∈ P
  · exact .inl (.inr r)
  have ne : c v w ≠ c v y := fun e => r (mem_insert.mpr (.inl e.symm))
  have wy : w ≠ y := fun e => ne (congrArg (c v) e)
  have same : c v y ≠ c w y := fun e => bad ⟨wy,.inl e.symm⟩
  have m : c w y ∈ P := by
    by_contra out
    obtain ⟨ys,vy,_⟩ := mem_nbr.mp (sub hy)
    exact stop 1 (.inl rfl) (clearOne hv
      ⟨hw,ys,vw,vy,wy,ne,fun e => out (mem_insert.mpr (.inl e.symm)),same⟩ v0 w0 z
      ⟨h,fun e => r (mem_insert_of_mem e),fun e => out (mem_insert_of_mem e)⟩)
  exact .inr (mem_biUnion.mpr ⟨_,mem_sdiff.mpr ⟨m,fun e => bad ⟨wy,.inr e⟩⟩,
    mem_filter.mpr ⟨hy,wy,rfl,same⟩⟩)

lemma limited (H : Caps c S B b A) (K : Caps c S D d A) (g : Fans q c S D v Y d)
    (tiny : ∀ i ∈ D, mass c S {i} ≤ 2*a) (budget : A ≤ a*d)
    (sub : T ⊆ S) (wide : ∀ w ∈ T, width q*b < (nbr c S B w).card)
    (side : ∀ w ∈ T, SparseSide c S Y B w b d) (db : d ≤ b)
    (size : F.card ≤ q)
    (miss : ∀ w ∈ T, v ≠ w ∧ ∃ P ⊆ F, c v w ∉ P ∧ ∀ i, Port q c S v w i → i ∈ P) :
    T.card ≤ 3*a := by
  classical
  have cost : Few (T ×ˢ Y) (fun z => ¬(z.1 ≠ z.2 ∧
      (c z.1 z.2 = c v z.2 ∨ c z.1 z.2 ∈ F))) (T.card*(block q*d)) :=
    rows fun w hw => by
      obtain ⟨ne,P,p,l,k⟩ := miss w hw
      apply (bottleneck H K g (sub hw) ne (wide _ hw) (side _ hw) db l k).imp
      exact fun _ _ n e => n ⟨e.1,e.2.imp_right (fun u => p u)⟩
  have cp : Few (Y ×ˢ T) (fun z => z.2 ≠ z.1 ∧ c z.2 z.1 = c v z.1) (Y.card*a) := by
    apply rows
    intro y hy
    obtain ⟨ys,_,e⟩ := mem_nbr.mp (g.2.1 hy)
    exact ⟨_,degree_bound H.sym ys (tiny _ e),fun w hw h =>
      mem_nbr.mpr ⟨sub hw,h.1.symm,mem_singleton.mpr ((H.sym ..).trans h.2)⟩⟩
  have fav : Few (T ×ˢ Y) (fun z => z.1 ≠ z.2 ∧ c z.1 z.2 ∈ F) (q*(2*A)) :=
    ⟨_,(mass_bound c S F A (fun i _ => H.all i)).trans (Nat.mul_le_mul_right _ size),
      fun z m e => mem_pairs.mpr ⟨sub (mem_product.mp m).1,
        (mem_nbr.mp (g.2.1 (mem_product.mp m).2)).1,e⟩⟩
  have z := (cost.add (cp.swap.add fav)).bound (by
    rintro ⟨w,y⟩ _
    by_cases k : w ≠ y ∧ (c w y = c v y ∨ c w y ∈ F)
    · exact .inr (k.2.imp (fun e => ⟨k.1,e⟩) (fun e => ⟨k.1,e⟩))
    exact .inl k)
  rw [card_product] at z
  have len := g.2.2.2
  by_contra! big
  have h : q*d ≤ block q*d := by
    unfold block
    linarith only [Nat.zero_le d,Nat.zero_le (q*d),Nat.zero_le (q^2*d)]
  have ht := Nat.mul_le_mul_left a h
  have pos := Nat.zero_le (a*(block q*d))
  linarith only [z,Nat.mul_le_mul_left q budget,ht,pos,Nat.mul_le_mul_left T.card len.le,
    Nat.mul_lt_mul_of_pos_right big (show 0 < Y.card by omega),Nat.mul_le_mul_left a len.le,
    Nat.zero_le (a*d)]

end Rainbow.Long
end

/- Height.lean -/
section
open Finset
namespace Rainbow.Long
open Nested
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T X Y Z : Finset V} {B D F : Finset C} {c : V → V → C}
  {v w y z x : V} {b A d q a t r i j m n L : ℕ}

variable {E : Finset V} {G P : Finset C} {l : C}

noncomputable def budget (r i : ℕ) := 10*(2*r+2-i)
noncomputable def allowance (r : ℕ) := 100*(r+1)

def Short (r : ℕ) (c : V → V → C) (S : Finset V) :=
  ∀ n v w T P, Run c S n v w T P → n ≤ 2*r

/-- A request leaves every element of E and G available. -/
def ReadyAt (r : ℕ) (c : V → V → C) (S : Finset V) (v : V)
    (E : Finset V) (G : Finset C) (i : ℕ) :=
  ∀ U : Finset V, ∀ F : Finset C, U.card ≤ budget r i → F.card ≤ budget r i →
    v ∉ U → Disjoint U E → Disjoint F G → ∃ n w, i ≤ n ∧ Clear c S n v w U F

abbrev FreeAt (r : ℕ) (c : V → V → C) (S : Finset V) (v : V) (i : ℕ) :=
  ReadyAt r c S v ∅ ∅ i

lemma extendTo {n : ℕ} (lo : 1 ≤ n) (hi : n ≤ 2)
    (bound : i ≤ r) (g : ReadyAt r c S w E G i)
    (x : X.card ≤ budget r (i+1)) (f : F.card ≤ budget r (i+1))
    (xs : Disjoint X E) (fs : Disjoint F G)
    (away : Clear c S n v w (X ∪ E) (F ∪ G)) :
    ∃ m z, i+1 ≤ m ∧ Clear c S m v z X F := by
  obtain ⟨T,P,h,a,b⟩ := away
  obtain ⟨tx,te⟩ := disjoint_union_right.mp a
  obtain ⟨pf,pg⟩ := disjoint_union_right.mp b
  have ct := h.count
  have u : (T.erase w ∪ X).card ≤ budget r i := by
    apply (card_union_le ..).trans
    have : (T.erase w).card ≤ T.card := card_erase_le
    unfold budget at x ⊢
    omega
  have u' : (P ∪ F).card ≤ budget r i := by
    apply (card_union_le ..).trans
    unfold budget at f ⊢
    omega
  obtain ⟨m,z,le,t⟩ := g _ _ u u' (by simp [disjoint_left.mp tx h.ends.2])
    (disjoint_union_left.mpr ⟨Disjoint.mono_left (erase_subset ..) te,xs⟩)
    (disjoint_union_left.mpr ⟨pg,fs⟩)
  exact ⟨_,z,by show i+1 ≤ n+m;omega,Clear.join h t tx pf⟩

lemma plainExtend (p : Clear c S n v w X F) (lo : 1 ≤ n) (hi : n ≤ 2)
    (bound : i ≤ r) (g : FreeAt r c S w i)
    (x : X.card ≤ budget r (i+1)) (f : F.card ≤ budget r (i+1)) :
    ∃ m z, i+1 ≤ m ∧ Clear c S m v z X F :=
  extendTo lo hi bound g x f (disjoint_empty_right _) (disjoint_empty_right _) (by simpa using p)

lemma terminal (sc : ∀ u v, c u v = c v u) (bad : Short r c S)
    (g : FreeAt r c S v r) (extra : ReadyAt r c S v E G (r+1)) : False := by
  obtain ⟨n,w,a,T,P,t,_,_⟩ := extra ∅ ∅ (by simp) (by simp) (by simp) (by simp) (by simp)
  have := bad _ _ _ _ _ t
  have := t.count
  obtain ⟨m,z,b,Y,Q,u,dy,dq⟩ := g (T.erase v) P
    ((card_erase_le ..).trans (by unfold budget;omega)) (by unfold budget;omega)
    (by simp) (by simp) (by simp)
  have h := (t.reverse sc).join u (fun x hx hy => by
    by_contra ne
    exact disjoint_left.mp dy hy (mem_erase.mpr ⟨ne,hx⟩)) dq.symm
  have := bad _ _ _ _ _ h
  omega

lemma firstFailure (P : ℕ → Prop) (r : ℕ) :
    (∀ i ≤ r, 0 < i → P i) ∨
    ∃ h < r, (∀ i ≤ h, 0 < i → P i) ∧ ¬ P (h+1) := by
  induction r with
  | zero => exact Or.inl (fun _ _ _ => by omega)
  | succ r ih =>
    rcases ih with a|⟨h,l,w,p⟩
    · by_cases s : P (r+1)
      · left
        intro i hi pi
        rcases hi.eq_or_lt with e|e
        · rwa [e]
        exact a i (by omega) pi
      exact Or.inr ⟨r,by omega,a,s⟩
    exact Or.inr ⟨h,by omega,w,p⟩

structure Profile (r : ℕ) (c : V → V → C) (S : Finset V) where
  ht : V → ℕ
  U : V → Finset V
  F : V → Finset C
  bound : ∀ v, ht v ≤ r
  offer : ∀ v ∈ S, ∀ i ≤ ht v, FreeAt r c S v i
  price : ∀ v, (U v).card ≤ budget r (ht v+1) ∧ (F v).card ≤ budget r (ht v+1) ∧ v ∉ U v
  stop : ∀ v n w, ht v+1 ≤ n → ¬ Clear c S n v w (U v) (F v)

theorem profile (hr : 2 ≤ r) (sc : ∀ u v, c u v = c v u) (bad : Short r c S) :
    Nonempty (Profile r c S) := by
  have each (v : V) : ∃ i U F, i ≤ r ∧ (v ∈ S → ∀ j ≤ i, FreeAt r c S v j) ∧
      ((U : Finset V).card ≤ budget r (i+1) ∧ (F : Finset C).card ≤ budget r (i+1) ∧ v ∉ U) ∧
      ∀ n w, i+1 ≤ n → ¬ Clear c S n v w U F := by
    rcases firstFailure (FreeAt r c S v) (r+1) with all|⟨i,le,haveAll,no⟩
    · exact (terminal sc bad (all r (by omega) (by omega)) (all (r+1) le_rfl (by omega))).elim
    unfold FreeAt ReadyAt at no
    push_neg at no
    obtain ⟨U,F,u,f,v0,_,_,h⟩ := no
    refine ⟨i,U,F,by omega,?_,⟨u,f,v0⟩,h⟩
    intro vs j hj
    by_cases e : j=0
    · subst j
      intro X G _ _ v0 _ _
      exact ⟨0,v,le_rfl,_,_,.nil vs,by simp [v0],by simp⟩
    exact haveAll j hj (by omega)
  choose h U F good using each
  exact ⟨⟨h,U,F,fun v => (good v).1,fun v => (good v).2.1,
    fun v => (good v).2.2.1,fun v => (good v).2.2.2⟩⟩

variable (p : Profile r c S)
lemma Profile.gate :
    ∃ f, (∀ v, (f v : Finset C).card ≤ allowance r) ∧ Gate c S p.ht f := by
  refine ⟨fun v => p.F v ∪ (p.U v).image (c v),fun v => ?_,?_⟩
  · obtain ⟨u,f,_⟩ := p.price v
    apply (card_union_le ..).trans
    apply (Nat.add_le_add f (card_image_le.trans u)).trans
    unfold budget allowance
    omega
  intro u hu v hv x _ l g
  by_contra! k
  obtain ⟨a,b,e⟩ := p.price u
  have one := clearOne hu g e
    (fun m => k.1 (mem_union_right _ (mem_image_of_mem _ m)))
    (fun m => k.2.1 (mem_union_right _ (mem_image_of_mem _ m)))
    (F:=p.F u) ⟨fun m => k.1 (mem_union_left _ m),fun m => k.2.1 (mem_union_left _ m),
      fun m => k.2.2 (mem_union_left _ m)⟩
  obtain ⟨n,w,h,t⟩ := plainExtend one le_rfl (by decide) (p.bound u) (p.offer _ hv _ l) a b
  exact p.stop _ _ _ h t

lemma Profile.hit (hw : w ∈ S) (le : p.ht v ≤ p.ht w) (out : w ∉ p.U v)
    (k : Port (allowance r) c S v w l) : l ∈ p.F v := by
  by_contra miss
  obtain ⟨a,b,e⟩ := p.price v
  obtain ⟨n,u,g⟩ := k.2 (p.U v) (p.F v) (a.trans (by unfold budget allowance;omega))
    (b.trans (by unfold budget allowance;omega)) e out miss
  obtain ⟨_,_,h,t⟩ := plainExtend g (by omega) (by omega) (p.bound v) (p.offer _ hw _ le) a b
  exact p.stop _ _ _ h t

lemma Profile.positive (p : Profile r c S) (h : Supply c S v 1 (allowance r)) : 0 < p.ht v := by
  by_contra! small
  obtain ⟨a,b,e⟩ := p.price v
  obtain ⟨_,g⟩ := h _ _ (a.trans (by unfold budget allowance;omega))
    (b.trans (by unfold budget allowance;omega)) e
  exact p.stop _ _ _ (by omega) g

end Rainbow.Long
end

/- Protection.lean -/
section
open Finset
namespace Rainbow.Long
open Nested
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T X Y Z : Finset V} {B D F : Finset C} {c : V → V → C}
  {v w y z x : V} {b A d q a t r i j m n L : ℕ}

variable {p : Profile r c S} {l : C}

def Near (p : Profile r c S) (z v : V) :=
  v ∈ S ∧ 0 < p.ht v ∧ v ∉ p.U z ∧ ∃ l, Port (allowance r) c S z v l

def Raised (p : Profile r c S) (z v : V) :=
  ReadyAt r c S v {z} (p.F z) (p.ht v+1)

noncomputable def index (p : Profile r c S) (z v : V) : ℕ := by
  classical
  exact if p.ht v < p.ht z ∨ Raised p z v then p.ht v else p.ht v - 1

lemma nearRaise (sc : ∀ u v, c u v = c v u) (zs : z ∈ S)
    (a : Near p z v) (eq : p.ht z = p.ht v) : Raised p z v := by
  obtain ⟨vs,_,out,l,k⟩ := a
  have kz := p.hit vs eq.le out k
  intro U F u f v0 ze fg
  have z0 : z ∉ U := by simpa using ze
  obtain ⟨n,t,g⟩ := (k.reverse sc).2 U F
    (u.trans (by unfold budget allowance;omega)) (f.trans (by unfold budget allowance;omega))
    v0 z0 (disjoint_right.mp fg kz)
  exact plainExtend g (by omega) (by omega) (p.bound v) (p.offer z zs _ eq.ge) u f

lemma top (sc : ∀ u v, c u v = c v u) (bad : Short r c S)
    (a : Near p z v) (b : Raised p z v) : p.ht v < r := by
  by_contra! h
  have eq := le_antisymm (p.bound v) h
  unfold Raised at b
  rw [eq] at b
  exact terminal sc bad (p.offer v a.1 _ h) b

lemma rangeIndex (sc : ∀ u v, c u v = c v u) (bad : Short r c S)
    (zs : z ∈ S) (pos : 0 < p.ht z) (a : Near p z v) :
    0 < index p z v ∧ index p z v < r := by
  have := a.2.1
  have := p.bound z
  have := p.bound v
  have := nearRaise sc zs a
  have := top sc bad a
  unfold index
  split
  · rename_i h
    rcases h with l|l
    · omega
    exact ⟨a.2.1,top sc bad a l⟩
  rename_i h
  obtain ⟨h1,h2⟩ := not_or.mp h
  have ne : p.ht z ≠ p.ht v := fun e => h2 (nearRaise sc zs a e)
  omega

def Barrier (p : Profile r c S) (z v : V) (U : Finset V) (F : Finset C) :=
  U.card ≤ budget r (p.ht v+1) ∧ F.card ≤ budget r (p.ht v+1) ∧ v ∉ U ∧
    Disjoint U {z} ∧ Disjoint F (p.F z) ∧
    (¬ Raised p z v → ∀ n w, p.ht v+1 ≤ n → ¬ Clear c S n v w U F)

lemma barrier (p : Profile r c S) (z v : V) : ∃ U F, Barrier p z v U F := by
  by_cases a : Raised p z v
  · exact ⟨∅,∅,by simp [Barrier,a]⟩
  unfold Raised ReadyAt at a
  push_neg at a
  obtain ⟨U,F,g,h,b,u,f,l⟩ := a
  exact ⟨U,F,g,h,b,u,f,fun _ => l⟩

/-- To transfer one extra step, the connecting route must leave the anchor
and all of its reserved colours untouched. -/
lemma blockRaise (a : Near p z v) (b : Near p z w)
    (step : p.ht v+1 = p.ht w) (s : Raised p z v) (t : ¬ Raised p z w)
    (h : Barrier p z w X F) (v0 : v ∉ X)
    (k : Port (allowance r) c S w v l) (out : l ∉ p.F z) : l ∈ F := by
  by_contra miss
  obtain ⟨u,f,w0,d,e,no⟩ := h
  obtain ⟨_,kv⟩ := a.2.2.2
  obtain ⟨_,kw⟩ := b.2.2.2
  have hf := (p.price z).2.1
  obtain ⟨n,le,g⟩ := k.2 (X ∪ {z}) (F ∪ p.F z)
    ((card_union_le ..).trans (by rw [card_singleton];unfold budget at u f hf;unfold allowance;omega))
    ((card_union_le ..).trans (by unfold budget at u f hf;unfold allowance;omega))
    (by simp [w0,kw.1.symm]) (by simp [v0,kv.1.symm]) (by simp [miss,out])
  unfold Raised at s
  rw [step] at s
  obtain ⟨m,y,lo,rte⟩ := extendTo (by omega : 1 ≤ n) (by omega) (p.bound w) s u f d e g
  exact no t _ _ lo rte

lemma tie (sc : ∀ u v, c u v = c v u) (zs : z ∈ S)
    (a : Near p z v) (b : Near p z w) (le : p.ht v < p.ht w)
    (eq : index p z v = index p z w) :
    p.ht v+1 = p.ht w ∧ Raised p z v ∧ ¬Raised p z w := by
  have := nearRaise sc zs b
  unfold index at eq
  have av := a.2.1
  split_ifs at eq with u d d
  · omega
  · obtain ⟨x,y⟩ := not_or.mp d
    have ne : p.ht z ≠ p.ht w := fun e => y (nearRaise sc zs b e)
    exact ⟨by omega,u.resolve_left (by omega),y⟩
  · omega
  · omega

/-- All near vertices can be assigned one of r-1 indices. Outside small
endpoint exceptions, a connection within one index is listed at both ends. -/
theorem protectedIndices (p : Profile r c S)
    (sc : ∀ u v, c u v = c v u) (bad : Short r c S)
    (zs : z ∈ S) (pos : 0 < p.ht z) :
    (∀ v, Near p z v → 0 < index p z v ∧ index p z v < r) ∧
    ∃ (U : V → Finset V) (F : V → Finset C),
      (∀ v, (U v).card ≤ allowance r) ∧ (∀ v, (F v).card ≤ allowance r) ∧
      ∀ v w, Near p z v → Near p z w → index p z v = index p z w →
        v ∉ U w → w ∉ U v → ∀ l, Port (allowance r) c S v w l → l ∈ F v ∩ F w := by
  choose X G h using barrier p z
  let U := fun v => p.U v ∪ X v
  let F := fun v => p.F v ∪ G v ∪ p.F z
  have each {v w : V} (a : Near p z v) (b : Near p z w)
      (eq : index p z v = index p z w) (wv : w ∉ U v)
      {l} (k : Port (allowance r) c S v w l) : l ∈ F v := by
    simp only [U,mem_union,not_or] at wv
    by_cases out : l ∈ p.F z
    · exact mem_union_right _ out
    apply mem_union_left
    rcases le_or_gt (p.ht v) (p.ht w) with le|le
    · exact mem_union_left _ (p.hit b.1 le wv.1 k)
    obtain ⟨step,s,t⟩ := tie sc zs b a le eq.symm
    exact mem_union_right _ (blockRaise b a step s t (h v) wv.2 k out)
  refine ⟨fun _ => rangeIndex sc bad zs pos,U,F,?_,?_,?_⟩
  · intro v
    have a := (p.price v).1
    have b := (h v).1
    apply (card_union_le ..).trans
    unfold budget at a b
    unfold allowance
    omega
  · intro v
    have a := (p.price v).2.1
    have b := (h v).2.1
    have t := (p.price z).2.1
    apply (card_union_le ..).trans
    have := card_union_le (p.F v) (G v)
    unfold budget at a b t
    unfold allowance
    omega
  intro v w a b e t u l k
  exact mem_inter.mpr ⟨each a b e u k,each b a e.symm t (k.reverse sc)⟩

end Rainbow.Long
end

/- Partners.lean -/
section
open Finset
namespace Rainbow.Long
open Nested
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T X Y Z : Finset V} {B D F : Finset C} {c : V → V → C}
  {v w y z x : V} {b A d q a t : ℕ}

variable {U : V → Finset V} {f : V → Finset C} {i : C}

noncomputable def demand (q : ℕ) := 1000*(q+1)

omit [DecidableEq C] in
lemma singletonMap (s : X ⊆ S) : MapCap X id S 1 :=
  ⟨fun _ e => s e,fun _ => card_le_one.mpr fun _ m _ n =>
    (mem_filter.mp m).2.trans (mem_filter.mp n).2.symm⟩

set_option maxHeartbeats 900000 in
theorem matched (H : Caps c S B b A) (K : Caps c S D b A)
    (tiny : ∀ i ∈ D, mass c S {i} ≤ 2*a) (ap : 0 < a) (tp : 0 < t)
    (ar : A ≤ t*a) (budget : A ≤ a*b)
    (xs : X ⊆ S) (ys : Y ⊆ S)
    (us : ∀ v, (U v).card ≤ q) (size : ∀ v, (f v).card ≤ q)
    (hold : ∀ v ∈ X, ∀ w ∈ Y, v ∉ U w → w ∉ U v →
      ∀ i, Port q c S v w i → i ∈ f v ∩ f w)
    (wide : ∀ w ∈ Y, width q*b < (nbr c S B w).card)
    (large : ∀ v ∈ X, 4*block q*b < (nbr c S D v).card)
    (nx : demand q*t ≤ X.card) (ny : demand q*a ≤ Y.card) : False := by
  classical
  have ex {L R : Finset V} : Few (L ×ˢ R) (fun e => e.2 ∈ U e.1) (L.card*q) :=
    rows fun i _ => ⟨_,us i,fun _ _ e => e⟩
  have cost := mutualCost H (singletonMap xs) (singletonMap ys) f size tp (r:=2*a) (by linarith)
  obtain ⟨P,p,hit⟩ := (cost.add (ex (L:=X) (R:=Y))).add (ex (L:=Y) (R:=X)).swap
  have l (v) (hv : v ∈ X) : (Y.filter fun w => (v,w) ∉ P).card ≤ 3*a := by
    obtain ⟨T,_,g⟩ := fan (q:=q) K (xs hv) Subset.rfl (large _ hv)
    apply limited H K g tiny budget ((filter_subset _ _).trans ys)
      (fun w hw => wide _ (mem_filter.mp hw).1) (fun _ _ => .inl le_rfl) le_rfl (size v)
    intro w hw
    obtain ⟨m,e⟩ := mem_filter.mp hw
    have out := fun q => e (hit (v,w) (mem_product.mpr ⟨hv,m⟩) q)
    refine ⟨fun eq => out (.inl (.inl (.inl eq))),f v ∩ f w,inter_subset_left,
      fun q => out (.inl (.inl (.inr (mem_inter.mp q)))),?_⟩
    exact hold v hv w m (fun a => out (.inr a)) (fun a => out (.inl (.inr a)))
  have e : ((X ×ˢ Y).filter fun e => e ∉ P).card ≤ X.card*(3*a) := by
    simpa only [card_filter,sum_product,sum_const,smul_eq_mul] using sum_le_sum l
  have s : X ×ˢ Y ⊆ P ∪ ((X ×ˢ Y).filter fun e => e ∉ P) := by
    intro i hi
    by_cases a : i ∈ P
    · exact mem_union_left _ a
    exact mem_union_right _ (mem_filter.mpr ⟨hi,a⟩)
  have bnd := (card_le_card s).trans ((card_union_le ..).trans (Nat.add_le_add p e))
  rw [card_product] at bnd
  unfold demand at nx ny
  have xp : 0 < X.card := lt_of_lt_of_le (by positivity) nx
  have yp : 0 < Y.card := lt_of_lt_of_le (by positivity) ny
  linarith only [bnd,Nat.mul_le_mul_left X.card ny,Nat.mul_le_mul_right Y.card nx,
    Nat.le_mul_of_pos_right X.card ap,Nat.le_mul_of_pos_right Y.card tp,
    Nat.mul_le_mul_left q (Nat.le_mul_of_pos_right X.card ap),
    Nat.mul_le_mul_left q (Nat.le_mul_of_pos_right Y.card tp),
    Nat.zero_le (q*X.card),Nat.zero_le (q*Y.card),Nat.mul_pos xp yp]

lemma surround {r : ℕ} (p : Profile r c S) (H : Caps c S B b A) (K : Caps c S D d A) (g : Fans (allowance r) c S D z Y d)
    (tiny : ∀ i ∈ D, mass c S {i} ≤ 2*a) (budget : A ≤ a*d)
    (sub : T ⊆ S) (wide : ∀ w ∈ T, width (allowance r)*b < (nbr c S B w).card)
    (side : ∀ w ∈ T, SparseSide c S Y B w b d) (db : d ≤ b)
    :
    ∃ X ⊆ T, T.card ≤ X.card + (3*a+allowance r+1) ∧ ∀ w ∈ X, Near p z w := by
  classical
  let X := T.filter (Near p z)
  let E := insert z (p.U z)
  let L := (T \ X) \ E
  have ls : L ⊆ T := sdiff_subset.trans sdiff_subset
  have bound : L.card ≤ 3*a := by
    apply limited H K g tiny budget (ls.trans sub) (fun w hw => wide w (ls hw))
      (fun w hw => side w (ls hw)) db (F:=∅) (by simp)
    intro w hw
    obtain ⟨a,e⟩ := mem_sdiff.mp hw
    simp only [E,mem_insert,not_or] at e
    refine ⟨Ne.symm e.1,∅,Subset.rfl,by simp,fun i pnew => ?_⟩
    have l := wide w (ls hw)
    have pos := p.positive (firm (q:=allowance r) H (sub (ls hw)) (by
      unfold width at l
      linarith only [l,Nat.zero_le ((allowance r+1)*b)]))
    exact ((mem_sdiff.mp a).2 (mem_filter.mpr ⟨ls hw,sub (ls hw),pos,e.2,i,pnew⟩)).elim
  have s : T ⊆ X ∪ E ∪ L := by
    intro v h
    simp only [L,mem_union,mem_sdiff,h]
    tauto
  have ep : E.card ≤ allowance r+1 := (card_insert_le ..).trans (by have := (p.price z).1;unfold Rainbow.Long.budget at this;unfold allowance;omega)
  refine ⟨X,filter_subset _ _,?_,fun _ h => (mem_filter.mp h).2⟩
  have := card_le_card s
  have := card_union_le (X ∪ E) L
  have := card_union_le X E
  omega

end Rainbow.Long
end

/- RowBound.lean -/
section
open Finset
namespace Rainbow.Long
open Nested
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T X Y Z : Finset V} {B D F : Finset C} {c : V → V → C}
  {v w y z x : V} {b A d q a t r i j m n L : ℕ}

variable {f : V → Finset C} {ρ : V → ℕ}

noncomputable def cost (q L : ℕ) := 2*(q*q)*(10000000000*((q+1)*L))

noncomputable def high (c : V → V → C) (S : Finset V) (B : Finset C) (l : ℕ) :=
  S.filter fun u => l < (nbr c S B u).card

theorem rowBound (H : Caps c S B b A) (h : Gate c S ρ f)
    (rk : ∀ v ∈ S, ρ v < q) (size : ∀ v, (f v).card ≤ q)
    (bd : b ≤ d) (tp : 0 < t) (lim : S.card*A*t ≤ (d*b)^2) (bal : A*d ≤ t*(d*b))
    (sq : ∃ p : ℕ, b ≤ p ∧ p^2 ≤ d*b ∧ S.card^2*b ≤ p^4)
    (cp : 1 ≤ L) :
    mass c S B ≤ cost q L*(d*b) +
      2 * ∑ x ∈ high c S B (L*d), (nbr c S B x).card := by
  let U := high c S B (L*d)
  let Z := S \ U
  have sub : Z ⊆ S := sdiff_subset
  have rest (v) (hv : v ∈ Z) : (nbr c Z B v).card ≤ L*d := by
    have a := mem_sdiff.mp hv
    apply (card_le_card (filter_subset_filter _ sub)).trans
    exact le_of_not_gt (fun t => a.2 (mem_filter.mpr ⟨a.1,t⟩))
  obtain ⟨e,be,ec,l⟩ := sq
  have dd := Nat.le_mul_of_pos_left d cp
  have zz := card_le_card sub
  have sm := bounded (H.sub sub Subset.rfl) (h.cut sub) (fun v hv => rk v (sub hv)) size rest
    (bd.trans dd) tp (le_trans (by gcongr) (lim.trans (by gcongr)))
    (by linarith only [Nat.mul_le_mul_left L bal])
    ⟨e,be,ec.trans (by gcongr),le_trans (by gcongr) l⟩
  have e' : S \ Z = U := Finset.sdiff_sdiff_eq_self (filter_subset _ _)
  have z := mass_drop H.sym B sub
  rw [e'] at z
  change _ ≤ _ + 2 * ∑ x ∈ U, _
  unfold cost
  linarith only [z,sm]

lemma crowd (H : Caps c S B b A) (h : Gate c S ρ f)
    (rk : ∀ v ∈ S, ρ v < q) (size : ∀ v, (f v).card ≤ q)
    (bd : b ≤ d) (tp : 0 < t) (lim : S.card*A*t ≤ (d*b)^2) (bal : A*d ≤ t*(d*b))
    (sq : ∃ p : ℕ, b ≤ p ∧ p^2 ≤ d*b ∧ S.card^2*b ≤ p^4)
    (cp : 1 ≤ L) (big : cost q L*(d*b)+2*(m*S.card) < mass c S B) :
    m ≤ (high c S B (L*d)).card := by
  have z := rowBound H h rk size bd tp lim bal sq cp
  by_contra! small
  have l := sum_le_sum (s:=high c S B (L*d)) (fun x _ =>
    show (nbr c S B x).card ≤ S.card from card_filter_le ..)
  rw [sum_const,smul_eq_mul] at l
  have := l.trans (Nat.mul_le_mul_right _ small.le)
  omega

lemma tallCost (c : V → V → C) (S : Finset V) (B : Finset C) (l : ℕ) :
    (high c S B l).card*l ≤ mass c S B := by
  let T := high c S B l
  rw [mass_rows,← smul_eq_mul,← sum_const]
  exact (sum_le_sum (s:=T) (fun _ e => (mem_filter.mp e).2.le)).trans
    (sum_le_sum_of_subset (filter_subset _ _))

end Rainbow.Long
end

/- Anchor.lean -/
section
open Finset
namespace Rainbow.Long
open Nested
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T X Y Z : Finset V} {B D F : Finset C} {c : V → V → C}
  {v w y z x : V} {b A d q a t r i j m n L : ℕ}

variable {f : V → Finset C} {ρ : V → ℕ}

lemma listed (K : Caps c S D d A) (h : Gate c S (ρ) f) (size : ∀ v, (f v).card ≤ q)
    (v0 : v ∈ S) (hy : y ∈ nbr c S D v)
    (good : FinishAt c (nbr c S D v) v (q+1) y) :
    c v y ∈ f v ∨ c v y ∈ f y := by
  obtain ⟨ys,vy,_⟩ := mem_nbr.mp hy
  have one (F : Finset C) (sz : F.card ≤ q) (out : c v y ∉ F) :
      ∃ x, Blade c S v (y,x) ∧ Avoid c v y x F := by
    obtain ⟨x,hx,ne,l,r,p⟩ := good {y} (insert (c v y) F)
      (by simp) ((card_insert_le ..).trans (by omega))
    obtain ⟨xs,vx,_⟩ := mem_nbr.mp hx
    simp only [mem_insert,mem_singleton,not_or] at ne l r
    exact ⟨x,⟨ys,xs,vy,vx,Ne.symm ne,Ne.symm r.1,Ne.symm l.1,p.symm⟩,out,r.2,l.2⟩
  by_contra! both
  rcases le_total (ρ v) (ρ y) with l|l
  · obtain ⟨x,b,k⟩ := one _ (size v) both.1
    exact k.2.2 (((h _ v0 _ ys _ b.right l b).resolve_left k.1).resolve_left k.2.1)
  obtain ⟨x,b,k⟩ := one _ (size y) both.2
  have e : Blade c S y (v,x) := ⟨v0,b.right,vy.symm,b.lr,b.vr,
    by change c y v ≠ c y x;rw [K.sym];exact b.first,
    by change c y v ≠ c v x;rw [K.sym];exact b.spokes,b.second.symm⟩
  have m := h _ ys _ v0 _ b.right l e
  rw [K.sym y v] at m
  exact k.2.1 ((m.resolve_left k.1).resolve_left k.2.2)

lemma overflow (K : Caps c S D d A) (h : Gate c S (ρ) f) (size : ∀ v, (f v).card ≤ q)
    (v0 : v ∈ S) (cut : 100*block q ≤ L) (high : L*d < (nbr c S D v).card)
    (few : (nbr c S D v \ T).card ≤ 4*block q*d) :
    (nbr c S D v).card ≤ 2*(T.filter fun y => v ≠ y ∧ c v y ∈ D ∩ f y).card := by
  classical
  let N := nbr c S D v
  let P := N.filter fun y => ¬ FinishAt c N v (q+1) y
  let Q := T.filter fun y => v ≠ y ∧ c v y ∈ D ∩ f y
  have price : P.card ≤ 1+2*((q+1)+(q+1)*d+d)+2*(q+1)*d :=
    bridge_bad K v0 (filter_subset _ _) (fun _ p => (mem_filter.mp p).2)
  obtain ⟨R,cost,hit⟩ := shade K v0 (Subset.refl N) (f v)
  have sub : N ⊆ (N \ T) ∪ P ∪ R ∪ Q := by
    intro y hy
    by_cases t : y ∈ T
    · by_cases r : FinishAt c N v (q+1) y
      · rcases listed K h size v0 hy r with e|e
        · exact mem_union_left _ (mem_union_right _ (hit _ hy e))
        exact mem_union_right _ (mem_filter.mpr ⟨t,(mem_nbr.mp hy).2.1,mem_inter.mpr
          ⟨(mem_nbr.mp hy).2.2,e⟩⟩)
      exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hy,r⟩)))
    exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨hy,t⟩)))
  have m := (card_le_card sub).trans (card_union_le ..)
  have := card_union_le ((N \ T) ∪ P) R
  have := card_union_le (N \ T) P
  have := K.pos
  have := Nat.mul_le_mul_right d (size v)
  change N.card ≤ 2*Q.card
  change L*d < N.card at high
  change (N \ T).card ≤ _ at few
  have bp := Nat.mul_le_mul_right d cut
  unfold block at bp few
  linarith only [bp,high,m,few,price,cost,card_union_le ((N \ T) ∪ P) R,
    card_union_le (N \ T) P,K.pos,Nat.mul_le_mul_left q K.pos,Nat.mul_le_mul_right d (size v),
    Nat.zero_le (q*d),Nat.zero_le (q^2*d)]

lemma paid (K : Caps c S D d A) (tiny : ∀ i ∈ D, mass c S {i} ≤ 2*a)
    (xs : X ⊆ S) (ts : T ⊆ S) (size : ∀ y, (f y).card ≤ q) :
    (∑ v ∈ X, (T.filter fun y => v ≠ y ∧ c v y ∈ D ∩ f y).card) ≤ T.card*(q*a) := by
  have e : (∑ v ∈ X, (T.filter fun y => v ≠ y ∧ c v y ∈ D ∩ f y).card) =
      ∑ y ∈ T, (X.filter fun v => v ≠ y ∧ c v y ∈ D ∩ f y).card := by
    simp only [card_filter];rw [sum_comm]
  rw [e,← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro y hy
  have sub : (X.filter fun v => v ≠ y ∧ c v y ∈ D ∩ f y) ⊆
      (D ∩ f y).biUnion fun i => nbr c S {i} y := by
    intro v hv
    obtain ⟨vx,ne,k⟩ := mem_filter.mp hv
    exact mem_biUnion.mpr ⟨_,k,mem_nbr.mpr ⟨xs vx,ne.symm,mem_singleton.mpr (K.sym ..)⟩⟩
  exact (card_le_card sub).trans ((card_biUnion_le_card_mul _ _ a fun _ hi =>
    degree_bound K.sym (ts hy) (tiny _ (mem_inter.mp hi).1)).trans
      (Nat.mul_le_mul_right _ ((card_le_card inter_subset_right).trans (size _))))

theorem anchor (K : Caps c S D d A) (h : Gate c S ρ f)
    (rk : ∀ v ∈ S, ρ v < q) (size : ∀ v, (f v).card ≤ q)
    (tiny : ∀ i ∈ D, mass c S {i} ≤ 2*a) (bd : d ≤ b) (tp : 0 < t)
    (lim : S.card*A*t ≤ (b*d)^2) (bal : A*b ≤ t*(b*d))
    (sq : ∃ p : ℕ, d ≤ p ∧ p^2 ≤ b*d ∧ S.card^2*d ≤ p^4)
    (cut : 100*block q ≤ L) (cp : 1 ≤ L) (ts : T ⊆ S)
    (big : cost q L*(b*d) + 4*(T.card*(q*a)) < mass c S D) :
    ∃ z Y, Fans q c S D z Y d ∧ ∀ y ∈ Y, y ∉ T := by
  have z := rowBound K h rk size bd tp lim bal sq cp
  let X := high c S D (L*b)
  have xs : X ⊆ S := filter_subset _ _
  by_contra! no
  have few (v) (hv : v ∈ X) : (nbr c S D v \ T).card ≤ 4*block q*d := by
    by_contra! large
    obtain ⟨Y,ys,g⟩ := fan (q:=q) K (xs hv) sdiff_subset large
    obtain ⟨y,hy,e⟩ := no v Y g
    exact (mem_sdiff.mp (ys hy)).2 e
  have both := sum_le_sum (s:=X) fun v hv =>
    overflow K h size (xs hv) cut ((Nat.mul_le_mul_left L bd).trans_lt (mem_filter.mp hv).2) (few v hv)
  rw [← mul_sum] at both
  have p := both.trans (Nat.mul_le_mul_left 2 (paid K tiny xs ts size))
  change _ ≤ _ + 2*∑ v ∈ X, (nbr c S D v).card at z
  linarith only [big,z,p]

end Rainbow.Long
end

/- Populations.lean -/
section
open Finset
namespace Rainbow.Long
open Nested
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T X Y Z : Finset V} {B D F : Finset C} {c : V → V → C}
  {v w y z x : V} {b A d q a t r i j m n L : ℕ}

noncomputable def cutoff (q : ℕ) := 100*block q
noncomputable def need (r : ℕ) := r*demand (allowance r) + allowance r + 5

lemma strongWidth (q : ℕ) : width q ≤ 4*block q := by
  unfold width block
  linarith only [Nat.zero_le q,Nat.zero_le (q^2)]

lemma margin (q : ℕ) : 4*block q ≤ 4*cutoff q := by
  unfold cutoff
  omega

lemma selectIndex (ι : V → ℕ) (good : ∀ v ∈ X, 0 < ι v ∧ ι v < r)
    (lt : r*m < X.card) :
    ∃ j, 0 < j ∧ j < r ∧ ∃ Y ⊆ X, m < Y.card ∧ ∀ v ∈ Y, ι v = j := by
  let L := fun j => X.filter fun v => ι v = j
  have sub : X ⊆ (range r).biUnion L := fun v hv =>
    mem_biUnion.mpr ⟨_,mem_range.mpr (good v hv).2,mem_filter.mpr ⟨hv,rfl⟩⟩
  by_contra no
  apply not_le_of_gt lt
  apply (card_le_card sub).trans
  apply le_trans _ (by rw [card_range] : (range r).card*m ≤ r*m)
  apply card_biUnion_le_card_mul
  intro j hj
  by_contra! big
  obtain ⟨v,hv⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) big)
  obtain ⟨vx,e⟩ := mem_filter.mp hv
  have j0 := (good v vx).1
  rw [e] at j0
  exact no ⟨j,j0,mem_range.mp hj,L j,filter_subset _ _,big,fun _ h => (mem_filter.mp h).2⟩

noncomputable def teams (c : V → V → C) (S : Finset V) (r b : ℕ)
    (B : ℕ → Finset C) (j : ℕ) := high c S (B j) (4*cutoff (allowance r)*b)

set_option maxHeartbeats 1100000 in
theorem conflict (hr : 2 ≤ r) (ap : 0 < a) (ad : A ≤ a*d) (db : d ≤ b)
    (B : ℕ → Finset C) (u t : ℕ → ℕ)
    (cap : ∀ j < r, Caps c S (B j) b A)
    (small : ∀ j < r, ∀ l ∈ B j, mass c S {l} ≤ 2*u j)
    (at' : ∀ j < r, a ≤ t j) (up : ∀ j < r, a ≤ u j)
    (product : ∀ j < r, A ≤ t j * u j)
    (spacing : ∀ i j, i < j → j < r → u i ≤ t j)
    (P : V → Prop) (ι : V → ℕ) (U : V → Finset V) (F : V → Finset C)
    (us : ∀ v, (U v).card ≤ allowance r) (fs : ∀ v, (F v).card ≤ allowance r)
    (hold : ∀ v w, P v → P w → ι v = ι w →
        v ∉ U w → w ∉ U v → ∀ l, Port (allowance r) c S v w l → l ∈ F v ∩ F w)
    (each : ∀ j < r, ∃ h, 0 < h ∧ h < r ∧ ∃ X ⊆ teams c S r b B j,
      demand (allowance r)*t j ≤ X.card ∧ ∀ v ∈ X, P v ∧ ι v = h) : False := by
  classical
  let W := fun j => high c S (B j) (4*cutoff (allowance r)*b)
  have sub (j) : W j ⊆ S := filter_subset _ _
  have wide (j) (w) (hw : w ∈ W j) :
      width (allowance r)*b < (nbr c S (B j) w).card :=
    (Nat.mul_le_mul_right b ((strongWidth _).trans (margin _))).trans_lt (mem_filter.mp hw).2
  choose h Xprop using each
  have diff (i j) (ij : i < j) (hj : j < r) :
      h i (ij.trans hj) ≠ h j hj := by
    intro eq
    have hi := ij.trans hj
    obtain ⟨_,_,X,sx,cx,ix⟩ := Xprop i hi
    obtain ⟨_,_,Z,sz,cz,iz⟩ := Xprop j hj
    exact matched (cap j hj) (cap i hi) (small i hi) (ap.trans_le (up i hi)) (ap.trans_le (at' i hi))
      (product i hi) (ad.trans (Nat.mul_le_mul (up i hi) db)) (sx.trans (sub i)) (sz.trans (sub j))
      us fs (fun v hv w hw => hold v w (ix _ hv).1 (iz _ hw).1
        ((ix _ hv).2.trans (eq.trans (iz _ hw).2.symm))) (fun w hw => wide j w (sz hw))
      (fun v hv => (Nat.mul_le_mul_right b (margin _)).trans_lt (mem_filter.mp (sx hv)).2)
      cx ((Nat.mul_le_mul_left _ (spacing _ _ ij hj)).trans cz)
  let H := fun j => if hj : j < r then h j hj else 0
  have inj : Set.InjOn H ↑(range r) := by
    intro i hi j hj e
    have a := mem_range.mp hi
    have b := mem_range.mp hj
    simp only [H,dif_pos a,dif_pos b] at e
    exact le_antisymm (le_of_not_gt (fun l => diff j i l a e.symm))
      (le_of_not_gt (fun l => diff i j l b e))
  have subH (j) (hj : j ∈ range r) : H j ∈ (range r).erase 0 := by
    have l := mem_range.mp hj
    simp only [H,dif_pos l]
    exact mem_erase.mpr ⟨(Xprop j l).1.ne',mem_range.mpr (Xprop j l).2.1⟩
  have sz := card_le_card_of_injOn H subH inj
  rw [card_erase_of_mem (mem_range.mpr (by omega : 0 < r)),card_range] at sz
  omega

/- A single fan reaches r populations across separated scales. -/
set_option maxHeartbeats 1100000 in
theorem populations (hr : 2 ≤ r) (p : Profile r c S) (bad : Short r c S)
    (K : Caps c S D d A) (g : Fans (allowance r) c S D z Y d)
    (tiny : ∀ l ∈ D, mass c S {l} ≤ 2*a) (ad : A ≤ a*d) (ap : 0 < a) (db : d ≤ b)
    (B : ℕ → Finset C) (u t : ℕ → ℕ)
    (cap : ∀ j < r, Caps c S (B j) b A)
    (small : ∀ j < r, ∀ l ∈ B j, mass c S {l} ≤ 2*u j)
    (at' : ∀ j < r, a ≤ t j) (up : ∀ j < r, a ≤ u j)
    (product : ∀ j < r, A ≤ t j * u j)
    (spacing : ∀ i j, i < j → j < r → u i ≤ t j)
    (outside : ∀ y ∈ Y, ∀ j < r, (nbr c S (B j) y).card ≤ cutoff (allowance r)*b)
    (many : ∀ j < r, need r*t j ≤ (high c S (B j) (4*cutoff (allowance r)*b)).card) : False := by
  classical
  let W := fun j => high c S (B j) (4*cutoff (allowance r)*b)
  have sub (j) : W j ⊆ S := filter_subset _ _
  have wide (j) (w) (hw : w ∈ W j) :
      width (allowance r)*b < (nbr c S (B j) w).card :=
    (Nat.mul_le_mul_right b ((strongWidth _).trans (margin _))).trans_lt (mem_filter.mp hw).2
  have zh : 0 < p.ht z := by
    have l := g.2.2.2.trans_le (card_le_card g.2.1)
    apply p.positive
    apply firm K g.1
    apply lt_of_le_of_lt _ l
    apply Nat.mul_le_mul_right
    unfold block
    linarith only [Nat.zero_le (allowance r),Nat.zero_le ((allowance r)^2)]
  obtain ⟨_,U,F,us,fs,hold⟩ := protectedIndices p K.sym bad g.1 zh
  have each (j) (hj : j < r) : ∃ h, 0 < h ∧ h < r ∧ ∃ X ⊆ W j,
      demand (allowance r)*t j ≤ X.card ∧ ∀ v ∈ X, Near p z v ∧ index p z v = h := by
    have side (w) (hw : w ∈ W j) : SparseSide c S Y (B j) w b d := by
      right
      intro y hy
      have h := (mem_filter.mp hw).2
      rw [mul_assoc] at h
      exact (Nat.mul_le_mul_left 4 (outside y hy j hj)).trans h.le
    obtain ⟨X,sx,loss,near⟩ := surround p (cap j hj) K g tiny ad (sub j) (wide j) side db
    have big := many j hj
    change need r*t j ≤ (W j).card at big
    have e := at' j hj
    have tp := ap.trans_le e
    have lt : r*(demand (allowance r)*t j) < X.card := by
      unfold need at big
      linarith only [big,loss,e,tp,Nat.le_mul_of_pos_right (allowance r) tp]
    obtain ⟨i,h,l,Z,tz,card,s⟩ := selectIndex (index p z) (fun _ h => rangeIndex K.sym bad g.1 zh (near _ h)) lt
    exact ⟨i,h,l,Z,tz.trans sx,card.le,fun v hv => ⟨near _ (tz hv),s v hv⟩⟩
  exact conflict hr ap ad db B u t cap small at' up product spacing (Near p z) (index p z) U F us fs hold each

lemma twoArms (sc : ∀ u v, c u v = c v u)
    (bad : ∀ n v w T P, Run c S n v w T P → n < 2*r)
    (g : FreeAt r c S v r) : False := by
  obtain ⟨n,w,a,T,P,t,_,_⟩ := g ∅ ∅ (by simp) (by simp) (by simp) (by simp) (by simp)
  have := bad _ _ _ _ _ t
  have := t.count
  obtain ⟨m,z,b,Y,Q,u,dy,dq⟩ := g (T.erase v) P
    ((card_erase_le ..).trans (by unfold budget;omega)) (by unfold budget;omega)
    (by simp) (by simp) (by simp)
  have h := (t.reverse sc).join u (fun x hx hy => by
    by_contra ne
    exact disjoint_left.mp dy hy (mem_erase.mpr ⟨ne,hx⟩)) dq.symm
  have := bad _ _ _ _ _ h
  omega

set_option maxHeartbeats 1000000 in
theorem evenPop (hr : 2 ≤ r) (p : Profile r c S)
    (sc : ∀ u v, c u v = c v u) (bad : ∀ n v w T P, Run c S n v w T P → n < 2*r)
    (ad : A ≤ a*d) (ap : 0 < a) (db : d ≤ b)
    (B : ℕ → Finset C) (u t : ℕ → ℕ)
    (cap : ∀ j < r, Caps c S (B j) b A)
    (small : ∀ j < r, ∀ l ∈ B j, mass c S {l} ≤ 2*u j)
    (at' : ∀ j < r, a ≤ t j) (up : ∀ j < r, a ≤ u j)
    (product : ∀ j < r, A ≤ t j * u j)
    (spacing : ∀ i j, i < j → j < r → u i ≤ t j)
    (many : ∀ j < r, need r*t j ≤ (high c S (B j) (4*cutoff (allowance r)*b)).card) : False := by
  classical
  let W := fun j => high c S (B j) (4*cutoff (allowance r)*b)
  have sub (j) : W j ⊆ S := filter_subset _ _
  have wide (j) (w) (hw : w ∈ W j) :
      width (allowance r)*b < (nbr c S (B j) w).card :=
    (Nat.mul_le_mul_right b ((strongWidth _).trans (margin _))).trans_lt (mem_filter.mp hw).2
  have us (v) : (p.U v).card ≤ allowance r :=
    (p.price v).1.trans (by unfold budget allowance;omega)
  have fs (v) : (p.F v).card ≤ allowance r :=
    (p.price v).2.1.trans (by unfold budget allowance;omega)
  refine conflict hr ap ad db B u t cap small at' up product spacing (· ∈ S) p.ht p.U p.F us fs ?_ ?_
  · intro v w a b eq vw wv l k
    exact mem_inter.mpr ⟨p.hit b eq.le wv k,p.hit a eq.ge vw (k.reverse sc)⟩
  intro j hj
  have good (v) (hv : v ∈ W j) : 0 < p.ht v ∧ p.ht v < r := by
    refine ⟨p.positive (firm (cap j hj) (sub _ hv) ?_),?_⟩
    · have h := wide j v hv
      unfold width at h
      linarith only [h,Nat.zero_le ((allowance r+1)*b)]
    by_contra! l
    exact twoArms sc bad (p.offer _ (sub j hv) _ l)
  have tp := ap.trans_le (at' j hj)
  have big : r*(demand (allowance r)*t j) < (W j).card := by
    apply lt_of_lt_of_le _ (many j hj)
    unfold need
    linarith only [tp,Nat.zero_le (allowance r*t j)]
  obtain ⟨i,h,l,Z,tz,card,s⟩ := selectIndex p.ht good big
  exact ⟨i,h,l,Z,tz,card.le,fun v hv => ⟨sub j (tz hv),s v hv⟩⟩

end Rainbow.Long
end
