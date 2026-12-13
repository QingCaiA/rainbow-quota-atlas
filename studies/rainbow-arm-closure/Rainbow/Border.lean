import Rainbow.Sums
import Rainbow.Paint
open Finset
namespace Rainbow.Long
open Nested
variable {V C : Type*} [DecidableEq V] {c : V → V → C}
  {S Y D Z : Finset V} {x y z : V} {j i : C} {p q : V → C}

def Legal (Z : Finset V) (j : C) (q : V → C) (x y : V) (i : C) :=
  (x ∉ Z → i = q x) ∧ (y ∉ Z → i = q y) ∧ (x ∈ Z → y ∈ Z → i=j)

omit [DecidableEq V] in
lemma Legal.flip (h : Legal Z j q x y i) : Legal Z j q y x i :=
  ⟨h.2.1,h.1,fun a b => h.2.2 b a⟩

structure Border (c : V → V → C) (S Y Z : Finset V) (j : C) (q p : V → C) : Prop where
  out : ∀ x ∈ S, x ∉ Y → ∀ y z, Blade c S x (y,z) → c x y = p x ∨ c x z = p x
  hub : ∀ x ∈ Y, ∀ y ∈ Y, ∀ z, Blade c S x (y,z) → Legal Z j q x y (c x y)
  sub : Y ⊆ S

lemma stepEdge {Z : Finset V} {q : V → C} (sym : ∀ x y, c x y = c y x) (h : Border c S Y Z j q p)
    (fresh : x ∉ S) (sub : D ⊆ Y) (i a : C)
    (same : ∀ y ∈ S, y ∉ Y → ∀ z ∈ D, c y z = p y)
    (sep : ∀ y ∈ D, ∀ z ∈ Y, z ∉ D → Legal Z j q y z (c y z)) :
    Border (extend c x (fun y => if y ∈ D then i else a)) (insert x S) Y Z j q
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


end Rainbow.Long
