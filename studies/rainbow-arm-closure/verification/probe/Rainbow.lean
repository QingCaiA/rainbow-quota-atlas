import Lean
namespace Rainbow
noncomputable def pin (x : Nat) : Nat := Classical.choose (show ∃ a, a = x from ⟨x,rfl⟩)
theorem stable (x : Nat) : pin x = x := Classical.choose_spec (show ∃ a, a = x from ⟨x,rfl⟩)
end Rainbow
