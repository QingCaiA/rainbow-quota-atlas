import Rainbow.Graph
import Rainbow.ModuleColor

/-!
# An obstruction from a block of twins

Pull the host partition back along a rainbow embedding. Both parts
must induce forests. On the side outside the twin block, every vertex
can have at most one neighbour in the block.
-/

open Finset
namespace Rainbow.Graph

variable {W V C : Type*} [DecidableEq W]
  {G : W → W → Prop} {X R : Finset W} {c : V → V → C} {Y : Finset V}

def SplitOne (G : W → W → Prop) (X : Finset W) : Prop :=
  ∃ R ⊆ X, ¬ HasCycle G R ∧ ¬ HasCycle G (X \ R) ∧
    ∀ x ∈ X \ R, ∀ y ∈ R, ∀ z ∈ R, G x y → G x z → y = z

/-- A circuit in any part of the source yields a rainbow cycle in the
corresponding host part. The oriented cycle has no reversed pair of arcs. -/
private theorem part_acyclic {f : W → V}
    (vf : Set.InjOn f ↑X)
    (ef : ∀ x ∈ X, ∀ y ∈ X, G x y → ∀ u ∈ X, ∀ v ∈ X, G u v →
      c (f x) (f y) = c (f u) (f v) → (x=u ∧ y=v) ∨ (x=v ∧ y=u))
    (sub : R ⊆ X) (loc : ∀ x ∈ R, f x ∈ Y)
    (no : ∀ l, 3 ≤ l → ¬ RingIn c Y ∅ l) : ¬ HasCycle G R := by
  rintro ⟨l,a,p⟩
  have ori := oriented (one_ring p.1 a p.2.1 p.2.2.1).1
  have inside (i : ℕ) (hi : i ∈ range l) : a i ∈ X := sub (p.sub (mem_image_of_mem _ hi))
  have nextIn (i : ℕ) (hi : i ∈ range l) : a (i+1) ∈ X :=
    sub (p.sub (ring_next p.2.1 (mem_range.mp hi)))
  apply no l p.1
  refine ⟨fun i => f (a i),congrArg f p.2.1,?_,?_,fun i hi =>
    ⟨loc _ (p.2.2.2 i hi).1,by simp⟩⟩
  · intro i hi j hj eq
    exact p.2.2.1 hi hj (vf (inside i hi) (inside j hj) eq)
  · intro i hi j hj eq
    rcases ef _ (inside i hi) _ (nextIn i hi) (p.2.2.2 i (mem_range.mp hi)).2
      _ (inside j hj) _ (nextIn j hj) (p.2.2.2 j (mem_range.mp hj)).2 eq with same|rev
    · exact p.2.2.1 hi hj same.1
    have first : (a i,a (i+1)) ∈ ringEdges l a := mem_image.mpr ⟨i,hi,rfl⟩
    have second : (a (i+1),a i) ∈ ringEdges l a :=
      mem_image.mpr ⟨j,hj,Prod.ext rev.2.symm rev.1.symm⟩
    exact (ori _ _ first second).elim

theorem copy_split_one [Fintype V] [DecidableEq V] (p : TwinPartition c Y)
    (emb : Copy c X G) : SplitOne G X := by
  obtain ⟨f,vf,ef⟩ := emb
  let R := X.filter fun x => f x ∈ Y
  have sub : R ⊆ X := filter_subset _ _
  have inside (x) (hx : x ∈ R) : f x ∈ Y := (mem_filter.mp hx).2
  have outside (x) (hx : x ∈ X \ R) : f x ∉ Y := fun a =>
    (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,a⟩)
  refine ⟨R,sub,part_acyclic vf ef sub inside p.2.1,
    part_acyclic vf ef sdiff_subset (fun x hx => mem_sdiff.mpr ⟨mem_univ _,outside x hx⟩)
      p.2.2,?_⟩
  intro x hx y hy z hz xy xz
  have xs := (mem_sdiff.mp hx).1
  have eq := p.1 _ (outside x hx) _ (inside y hy) _ (inside z hz)
  rcases ef x xs y (sub hy) xy x xs z (sub hz) xz eq with same|rev
  · exact same.2
  · exact rev.2.trans rev.1

end Rainbow.Graph
