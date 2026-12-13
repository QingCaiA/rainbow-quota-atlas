import Rainbow.Odd106

/-! Same-scale sharpness. Rounding and reverse bound from Sharp100. -/
open Finset Filter
namespace Rainbow.Crossing
open Ranks Substitution
variable {r : ℕ}

theorem sharp (hr : 2 ≤ r) {m : ℕ} (hm : 3 ≤ m) (L R : ℕ) :
    ∃ B M : ℕ, 1 ≤ B ∧ 1 ≤ M ∧ ∀ᶠ k : ℕ in atTop, ∃ x : ℕ, 1 ≤ x ∧
      bulk r x ≤ k ∧ k ≤ B*bulk r x ∧
      (∃ e : Fin k → ℕ, (∑ i, e i) = (size r x).choose 2 ∧
        (∃ c : Fin (size r x) → Fin (size r x) → Fin k, Matches e c) ∧
        ∀ c : Fin (size r x) → Fin (size r x) → Fin k, Matches e c → RichPairs c univ r x m L R) ∧
      ∀ e : Fin k → ℕ, (∑ i, e i) = (size r x).choose 2 →
        ∃ c : Fin (size r x) → Fin (size r x) → Fin k, Matches e c ∧
          ∀ j < r, ∀ a ≥ 1, (EvenScale.centres c univ (r-j) a).card ≤ M*quota r x j := by
  let b := oddLabels r m L R
  let P := 2*(r+1)*b+2
  let B := P*2^(4*r+2)
  let M := Substitution.factor r B
  let T := 2*B + divisor r B * M
  have bp : 1 ≤ b := (labels_pos ..).trans (Nat.le_add_right ..)
  have pp : 1 ≤ P := by unfold P;omega
  have ub : 1 ≤ B := Nat.mul_pos pp (pow_pos (by decide : 0 < (2:ℕ)) _)
  have mp : 1 ≤ M := factorPos r B ub
  refine ⟨B,M,ub,mp,?_⟩
  filter_upwards [bracket r P T pp,eventually_ge_atTop 1] with k ex hk
  obtain ⟨x,large,lo,hi⟩ := ex
  have px : 1 ≤ x := by omega
  have sq : T ≤ x^2 := (show T ≤ x by omega).trans (by simpa using Nat.pow_le_pow_right px (by decide : 1 ≤ 2))
  have fit : 2*k ≤ size r x := by
    apply (Nat.mul_le_mul_left 2 hi).trans
    change 2*(B*bulk r x) ≤ size r x
    rw [← mul_assoc,mul_comm (2*B)]
    apply (Nat.mul_le_mul_left _ (show 2*B ≤ x^2 by unfold T at sq;omega)).trans
    unfold bulk size;rw [← pow_add,show 4*r+2+2=4*r+4 by omega]
  have huge : divisor r B*Substitution.factor r B ≤ x^2 :=
    (Nat.le_add_left _ (2*B)).trans sq
  refine ⟨x,px,(Nat.le_mul_of_pos_left _ pp).trans lo,hi,?_,fun e he => schedule ub hk huge hi e he⟩
  obtain ⟨e,sum,can,all⟩ := stock_vector (r:=r) (x:=x) (k:=k) (R:=0) hr bp px (by omega) lo fit
  refine ⟨e,sum,can,?_⟩
  intro c p j jr
  apply oddPool hr px hm jr
  simpa only [sdiff_empty] using all c p.1 p.2 ∅ (by simp)

end Rainbow.Crossing
