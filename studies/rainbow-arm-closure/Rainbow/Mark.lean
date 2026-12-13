import Rainbow.Payments
import Rainbow.ModuleColor
import Rainbow.Fork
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

lemma stepMark (sym : ∀ x y, c x y = c y x) (h : Mark c S Y j p)
    (fresh : x ∉ S) (sub : D ⊆ Y) (i a : C)
    (same : ∀ y ∈ S, y ∉ Y → ∀ z ∈ D, c y z = p y)
    (sep : ∀ y ∈ D, ∀ z ∈ Y, z ∉ D → c y z = j) :
    Mark (extend c x (fun y => if y ∈ D then i else a)) (insert x S) Y j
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
    · rw [sym];exact sep v e u hu d
    · exact (b.second (by simp [extend,nu,nv,d,e])).elim
  exact h.hub u hu v hv w (keep fresh us vs ws b)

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
