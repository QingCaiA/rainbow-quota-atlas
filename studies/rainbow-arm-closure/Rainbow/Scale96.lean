import Rainbow.Funds92

/-! The host order, common mass cap and r palette sizes and the square-root unit (index zero). -/
open Finset
namespace Rainbow.Ranks.EvenScale

noncomputable def size (r x : ℕ) := x^(4*r+6)
noncomputable def bulk (r x : ℕ) := x^(4*r+4)
noncomputable def ceiling (r x : ℕ) := x^(4*r+8)
noncomputable def quota (r x i : ℕ) := x^(2*r+4+2*i)

/-- Each palette keeps at least half of its original mass on S. -/
def Stock {V C : Type*} [DecidableEq V] [DecidableEq C]
    (c : V → V → C) (S : Finset V) (r x M : ℕ) :=
  (∀ u v, c u v = c v u) ∧ S.card ≤ size r x ∧
  (∀ i, mass c S {i} ≤ 2*ceiling r x) ∧
  ∀ i < r, ∃ B : Finset C, (∀ j ∈ B, mass c S {j} ≤ 2*quota r x (i+1)) ∧
    M*bulk r x*quota r x (i+1) ≤ mass c S B ∧ mass c S B ≤ 2*(M*bulk r x*quota r x (i+1))

lemma square (r x : ℕ) : ceiling r x = quota r x 0 ^ 2 := by
  unfold ceiling quota
  rw [← pow_mul]
  congr 1
  omega

end Rainbow.Ranks.EvenScale
