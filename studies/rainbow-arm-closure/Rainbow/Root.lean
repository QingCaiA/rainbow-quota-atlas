import Rainbow.Return
import Rainbow.Windmill

/-! Prescribing the first vertex and protecting both vertices and colours. -/
open Finset
namespace Rainbow
variable {V C : Type*}

def RootCycle (c : V → V → C) (S : Finset V) (F : Finset C) (v : V) (l : ℕ) : Prop :=
  ∃ f : ℕ → V, f 0 = v ∧ f l = f 0 ∧ Set.InjOn f ↑(range l) ∧
    Set.InjOn (fun i => c (f i) (f (i+1))) ↑(range l) ∧
    ∀ i < l, f i ∈ S ∧ c (f i) (f (i+1)) ∉ F

def RootSupply [DecidableEq V] (c : V → V → C) (S : Finset V) (v : V) (h : ℕ) : Prop :=
  ∀ (U : Finset V) (F : Finset C), U.card ≤ h → F.card ≤ h → v ∉ U →
    ∀ l : ℕ, 3 ≤ l → l ≤ h → RootCycle c (S \ U) F v l

def Blocked [DecidableEq V] [DecidableEq C] (c : V → V → C) (S : Finset V) (v : V)
    (D : Finset C) (h : ℕ) : Prop :=
  ∃ U : Finset V, U.card ≤ h ∧ v ∉ U ∧ U.image (c v) ⊆ D ∧
    ∃ l : ℕ, 3 ≤ l ∧ l ≤ h ∧ ¬ RootCycle c (S \ U) D v l

end Rainbow
