import Rainbow.LongCore0
import Rainbow.HierarchyAll

open Finset
namespace Rainbow.Long
open ChainRate
variable {k n r R L : ℕ}

noncomputable def factor (r : ℕ) := 2*((r+1)*(coefficient r+1))

lemma factorMin (r : ℕ) : 2 ≤ factor r := by
  have : 0 < (r+1)*(coefficient r+1) := by positivity
  unfold factor
  omega

end Rainbow.Long
