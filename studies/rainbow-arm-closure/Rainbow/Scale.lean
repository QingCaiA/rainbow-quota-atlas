import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The fourth scale. The logarithm is natural. -/
open Filter Real
namespace Rainbow.ChainRate

noncomputable def unit (k : ℕ) : ℝ := ((k:ℝ) / log k) ^ ((1:ℝ) / 3)
noncomputable def rate (k : ℕ) : ℝ := (k:ℝ) * unit k

structure Regular (k : ℕ) : Prop where
  pos : 1 ≤ k
  big : 512 ≤ unit k
  lower : 1 ≤ log k
  upper : log k ≤ unit k
  eq : unit k ^ 3 * log k = k

lemma regular : ∀ᶠ k : ℕ in atTop, Regular k := by
  have logs : Tendsto (fun k : ℕ => log k) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have rat : Tendsto (fun k : ℕ => (k:ℝ)/(log k)^4) atTop atTop := by
    refine ((tendsto_exp_div_pow_atTop 4).comp logs).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    simp only [Function.comp_apply,exp_log (Nat.cast_pos.mpr hk)]
  filter_upwards [eventually_ge_atTop 1,logs.eventually (eventually_ge_atTop 512),
    rat.eventually (eventually_ge_atTop 1)] with k hk hl hm
  have pl : 0 < log k := by linarith
  have eq : unit k ^ 3 * log k = k := by
    unfold unit
    rw [← Real.rpow_mul_natCast (by positivity)]
    rw [show (1:ℝ)/3 * (↑(3:ℕ) : ℝ) = 1 by norm_num,rpow_one,div_mul_cancel₀ _ pl.ne']
  have up : log k ≤ unit k := by
    apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by unfold unit; positivity)
    apply le_of_mul_le_mul_right _ pl
    linarith only [eq,(le_div_iff₀ (by positivity : 0 < (log k)^4)).mp hm]
  exact ⟨hk,hl.trans up,by linarith,up,eq⟩

variable {k : ℕ}

lemma Regular.cube (h : Regular k) : unit k ^ 3 ≤ k := by
  have hu := h.big
  linarith only [h.eq,mul_le_mul_of_nonneg_left h.lower (by positivity : 0 ≤ unit k ^ 3)]

lemma Regular.log_bound (h : Regular k) : log k ≤ 4*log (unit k) := by
  have hu := h.big
  have eq : (k:ℝ) ≤ unit k ^ 4 := by
    linarith only [h.eq,mul_le_mul_of_nonneg_left h.upper (by positivity : 0 ≤ unit k ^ 3)]
  have hp := h.pos
  have v := log_le_log (by positivity) eq
  rw [log_pow] at v
  norm_num at v
  exact v

theorem formula (h : Regular k) : rate k = ((k:ℝ)^4 / log k)^((1:ℝ)/3) := by
  have hp := h.pos
  have hl := h.lower
  have hu := h.big
  apply le_antisymm <;> apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0)
    (by try unfold rate
        positivity) <;>
    rw [← Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ (k:ℝ)^4 / log k),
      show (1:ℝ)/3 * (↑(3:ℕ) : ℝ) = 1 by norm_num,rpow_one] <;>
    unfold rate <;> rw [mul_pow] <;>
    first | apply (le_div_iff₀ (by positivity)).mpr; linarith only [congrArg (fun x => (k:ℝ)^3*x) h.eq]
          | apply (div_le_iff₀ (by positivity)).mpr; linarith only [congrArg (fun x => (k:ℝ)^3*x) h.eq]

lemma Regular.one (h : Regular k) : 1 ≤ rate k := by
  unfold rate
  simpa using mul_le_mul (show (1:ℝ) ≤ k by exact_mod_cast h.pos)
    (show 1 ≤ unit k by linarith only [h.big]) (by norm_num) (by positivity)

end Rainbow.ChainRate
