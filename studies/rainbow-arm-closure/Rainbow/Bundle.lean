import Rainbow.UpperCuts

/-! Equal packets covering all cross edges in one row. -/
open Finset
namespace Rainbow
open Cuts
variable {k : ℕ}

def packets (x t : ℕ) : Pool k :=
  fun e => ∃ g : Money k, (∑ i, g i) = x ∧ ∀ i, e i = g i*t

end Rainbow
