import Rainbow.Root

open Finset
namespace Rainbow
variable {V C : Type*} {S : Finset V} {c : V → V → C}

/-- Put a specified occurrence of a vertex first without changing any cyclic edge. -/
theorem rotate_root {f : ℕ → V} {l i : ℕ} {F : Finset C} (hi : i < l)
    (cl : f l = f 0) (inj : Set.InjOn f ↑(range l))
    (edges : Set.InjOn (fun j => c (f j) (f (j+1))) ↑(range l))
    (mem : ∀ j < l, f j ∈ S ∧ c (f j) (f (j+1)) ∉ F) :
    RootCycle c S F (f i) l := by
  let p := fun j => if i+j < l then i+j else i+j-l
  have lt (j : ℕ) (hj : j < l) : p j < l := by unfold p; split <;> omega
  have mono (j k : ℕ) (hj : j < l) (hk : k < l) (e : p j = p k) : j = k := by
    unfold p at e
    split_ifs at e <;> omega
  have step (j : ℕ) (hj : j < l) : f (p (j+1)) = f (p j + 1) := by
    by_cases e : i+j+1 = l
    · rw [show p (j+1) = 0 by unfold p; split <;> omega,
        show p j + 1 = l by unfold p; split <;> omega,cl]
    rw [show p (j+1) = p j + 1 by unfold p; split_ifs <;> omega]
  refine ⟨fun j => f (p j), by simp [p,hi], by simp [p,hi], ?_, ?_, ?_⟩
  · intro j hj k hk h
    exact mono j k (mem_range.mp hj) (mem_range.mp hk)
      (inj (mem_range.mpr (lt j (mem_range.mp hj))) (mem_range.mpr (lt k (mem_range.mp hk))) h)
  · intro j hj k hk h
    change c (f (p j)) (f (p (j+1))) = c (f (p k)) (f (p (k+1))) at h
    rw [step j (mem_range.mp hj),step k (mem_range.mp hk)] at h
    exact mono j k (mem_range.mp hj) (mem_range.mp hk)
      (edges (mem_range.mpr (lt j (mem_range.mp hj))) (mem_range.mpr (lt k (mem_range.mp hk))) h)
  · intro j hj
    dsimp only
    rw [step j hj]
    exact mem _ (lt j hj)

end Rainbow
