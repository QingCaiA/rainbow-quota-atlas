import Mathlib.Data.Nat.Lattice
namespace Rainbow
noncomputable def level (P : Set ℕ) := sInf P
theorem existsLevel {P : Set ℕ} (h : P.Nonempty) : level P ∈ P := Nat.sInf_mem h
end Rainbow
