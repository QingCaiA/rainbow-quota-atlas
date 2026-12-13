import Rainbow.Funds92

/-! The host order, common mass cap and r+1 palette sizes. -/
open Finset
namespace Rainbow.Ranks

noncomputable def size (r x : ℕ) := x^(4*r+4)
noncomputable def bulk (r x : ℕ) := x^(4*r+2)
noncomputable def ceiling (r x : ℕ) := x^(4*r+6)
noncomputable def quota (r x i : ℕ) := x^(2*r+2+2*i)

/-- Each palette keeps at least half of its original mass on S. -/
def Stock {V C : Type*} [DecidableEq V] [DecidableEq C]
    (c : V → V → C) (S : Finset V) (r x M : ℕ) :=
  (∀ u v, c u v = c v u) ∧ S.card ≤ size r x ∧
  (∀ i, mass c S {i} ≤ 2*ceiling r x) ∧
  ∀ i ≤ r, ∃ B : Finset C, (∀ j ∈ B, mass c S {j} ≤ 2*quota r x i) ∧
    M*bulk r x*quota r x i ≤ mass c S B ∧ mass c S B ≤ 2*(M*bulk r x*quota r x i)

end Rainbow.Ranks
