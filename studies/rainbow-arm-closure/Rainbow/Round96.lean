import Rainbow.Vector96
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Rounding at a fixed depth. The order and the quotas are integral.
Only the threshold for k needs to depend on the deletion budget R. -/

open Finset Filter
namespace Rainbow.Ranks.EvenScale

noncomputable def baseRoot (r k : ℕ) := (k:ℝ)^(1/(↑(4*r+4 : ℕ):ℝ))

lemma baseRoot_pow (r k : ℕ) : baseRoot r k ^ (4*r+4) = (k:ℝ) := by
  unfold baseRoot
  rw [← Real.rpow_mul_natCast (by positivity),div_mul_cancel₀ _ (by positivity),Real.rpow_one]

lemma baseRoot_order (r k : ℕ) :
    baseRoot r k ^ (4*r+6) = (k:ℝ)^(1 + 1 / (2*(r:ℝ)+2)) := by
  unfold baseRoot
  rw [← Real.rpow_mul_natCast (by positivity)]
  congr 1
  rw [div_mul_eq_mul_div,one_mul,div_eq_iff (by positivity)]
  push_cast
  linarith only [div_mul_cancel₀ (1:ℝ) (show 2*(r:ℝ)+2 ≠ 0 by positivity)]

set_option maxHeartbeats 800000 in
lemma round_order (r P R : ℕ) (pos : 1 ≤ P) :
    ∀ᶠ k : ℕ in atTop, ∃ x : ℕ, 1 ≤ x ∧ 2*R ≤ x ∧ P*bulk r x ≤ k ∧ 2*k ≤ size r x ∧
      (k:ℝ)^(1 + 1 / (2*(r:ℝ)+2)) ≤ (↑((2*P)^(4*r+6):ℕ):ℝ)*↑(size r x) := by
  let T := 2*(2*P)^(4*r+4) + 2*R + 1
  filter_upwards [eventually_ge_atTop ((T*P)^(4*r+4))] with k big
  have pp : 0 < (P:ℝ) := by positivity
  have fk : 0 ≤ baseRoot r k := by unfold baseRoot; positivity
  have start : (T:ℝ)*P ≤ baseRoot r k := by
    apply le_of_pow_le_pow_left₀ (by omega : 4*r+4 ≠ 0) fk
    rw [baseRoot_pow]
    exact_mod_cast big
  let x := ⌊baseRoot r k / P⌋₊
  have tx : T ≤ x := Nat.le_floor ((le_div_iff₀ pp).mpr start)
  have px : 1 ≤ x := by unfold T at tx; omega
  have room : 2*R ≤ x := by unfold T at tx; omega
  have l : (x:ℝ)*P ≤ baseRoot r k := (le_div_iff₀ pp).mp (Nat.floor_le (by positivity))
  have u : baseRoot r k ≤ (2*P:ℝ)*x := by
    have a := (div_lt_iff₀ pp).mp (Nat.lt_floor_add_one (baseRoot r k/P))
    change baseRoot r k < ((x:ℝ)+1)*P at a
    linarith only [a,mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ x by exact_mod_cast px) pp.le]
  have p := pow_le_pow_left₀ (by positivity) l (4*r+4)
  have q := pow_le_pow_left₀ fk u (4*r+4)
  rw [baseRoot_pow,mul_pow] at p q
  refine ⟨x,px,room,?_,?_,?_⟩
  · have h : x^(4*r+4)*P^(4*r+4) ≤ k := by exact_mod_cast p
    have a : P ≤ P^(4*r+4) := by
      simpa only [pow_one] using Nat.pow_le_pow_right pos (show 1 ≤ 4*r+4 by omega)
    rw [mul_comm]
    exact (Nat.mul_le_mul_left _ a).trans h
  · have z : k ≤ (2*P)^(4*r+4)*x^(4*r+4) := by exact_mod_cast q
    have t : 2*(2*P)^(4*r+4) ≤ x^2 := by
      apply le_trans (b:=x)
      · unfold T at tx; omega
      simpa only [pow_one] using Nat.pow_le_pow_right px (show 1 ≤ 2 by decide)
    apply (Nat.mul_le_mul_left 2 z).trans
    rw [← mul_assoc]
    apply (Nat.mul_le_mul_right _ t).trans
    unfold size
    rw [← pow_add,show 2+(4*r+4) = 4*r+6 by omega]
  · have h := pow_le_pow_left₀ fk u (4*r+6)
    rw [baseRoot_order,mul_pow] at h
    unfold size
    push_cast
    exact h

/-- One realizable vector per k. Its guarantee is uniform in the choice of
realization and in the subsequent removal of at most R times the square-root unit. -/
theorem stocks (r M R : ℕ) (hm : 2*R ≤ M) :
    ∃ D : ℕ, 0 < D ∧ ∀ᶠ k : ℕ in atTop, ∃ x : ℕ, 1 ≤ x ∧
      (k:ℝ)^(1 + 1 / (2*(r:ℝ)+2)) / D ≤ (size r x:ℝ) ∧
      ∃ e : Fin k → ℕ, (∑ i, e i) = (size r x).choose 2 ∧
        (∃ c : Fin (size r x) → Fin (size r x) → Fin k, (∀ u v, c u v = c v u) ∧
          ∀ i, mass c univ {i} = 2*e i) ∧
        ∀ c : Fin (size r x) → Fin (size r x) → Fin k, (∀ u v, c u v = c v u) →
          (∀ i, mass c univ {i} = 2*e i) →
          ∀ U : Finset (Fin (size r x)), U.card ≤ R*quota r x 0 → Stock c (univ \ U) r x M := by
  let P := 2*r*M+2
  have pp : 1 ≤ P := by unfold P; omega
  let D := (2*P)^(4*r+6)
  have dp : 0 < D := by unfold D; positivity
  refine ⟨D,dp,?_⟩
  filter_upwards [round_order r P R pp] with k h
  obtain ⟨x,hx,_,space,hk,bound⟩ := h
  refine ⟨x,hx,(div_le_iff₀ (by positivity : (0:ℝ)<D)).mpr ?_,stock_vector hx hm space hk⟩
  rw [mul_comm (↑(size r x) : ℝ)]
  exact bound

end Rainbow.Ranks.EvenScale
