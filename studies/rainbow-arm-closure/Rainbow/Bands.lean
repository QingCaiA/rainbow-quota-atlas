import Rainbow.Incidence
import Mathlib.Data.Nat.Log

/-! A partition by doubling intervals, with the number of intervals
controlled by the natural logarithm. -/

open Finset
namespace Rainbow.Layer

private lemma band_count (n : ℕ) :
    ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ 4 * (1 + Real.log n) := by
  by_cases e : n = 0
  · norm_num [e,Nat.log_zero_right]
  have hn : (2:ℝ) ^ (Nat.log 2 n) ≤ (n:ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 e
  have le := Real.log_le_log (by positivity) hn
  rw [Real.log_pow] at le
  have low : (1:ℝ) / 2 ≤ Real.log 2 := by
    have a := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2⁻¹ by norm_num)
    rw [Real.log_inv] at a
    linarith only [a]
  have p : 0 ≤ (Nat.log 2 n:ℝ) := by positivity
  push_cast
  linarith only [le, mul_le_mul_of_nonneg_left low p, p]

/-- The intervals start at d. A function supported on the retained
vertices has its exact total preserved, and a general total can only drop. -/
theorem bands {V : Type*} (S : Finset V) (h : V → ℕ) (d : ℕ) (hd : 1 ≤ d)
    (hh : ∀ v ∈ S, h v ≤ S.card) :
    ∃ (J : Finset ℕ) (X : ℕ → Finset V), (J.card:ℝ) ≤ 4*(1+Real.log S.card) ∧
      (∀ L ∈ J, d ≤ L ∧ X L ⊆ S ∧ ∀ v ∈ X L, L ≤ h v ∧ h v < 2*L) ∧
      (∀ f : V → ℕ, (∀ v ∈ S, h v < d → f v = 0) →
        (∑ L ∈ J, ∑ v ∈ X L, f v) = ∑ v ∈ S, f v) ∧
      (∀ f : V → ℕ, (∑ L ∈ J, ∑ v ∈ X L, f v) ≤ ∑ v ∈ S, f v) := by
  let start := fun j : ℕ => 2^j * d
  let J := (range (Nat.log 2 S.card + 1)).image start
  let base := fun v => start (Nat.log 2 (h v / d))
  let T := S.filter fun v => d ≤ h v
  let X := fun L => T.filter fun v => base v = L
  have st : T ⊆ S := filter_subset _ _
  have mem (v : V) (hv : v ∈ T) : base v ∈ J := by
    apply mem_image_of_mem
    apply mem_range.mpr
    exact Nat.lt_succ_of_le (Nat.log_mono_right ((Nat.div_le_self _ _).trans (hh v (st hv))))
  have total (f : V → ℕ) : (∑ L ∈ J, ∑ v ∈ X L, f v) = ∑ v ∈ T, f v := by
    simp only [X, sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro v hv
    simp [mem v hv]
  refine ⟨J,X,?_,?_,?_,?_⟩
  · apply le_trans _ (band_count S.card)
    exact_mod_cast (card_image_le (f := start) (s := range (Nat.log 2 S.card + 1))).trans
      (card_range _).le
  · intro L hL
    obtain ⟨j,_,rfl⟩ := mem_image.mp hL
    refine ⟨Nat.le_mul_of_pos_left d (by positivity), (filter_subset _ _).trans st, ?_⟩
    intro v hv
    obtain ⟨vt,eq⟩ := mem_filter.mp hv
    have dp : 0 < d := hd
    have pos : 0 < h v / d := Nat.div_pos (mem_filter.mp vt).2 dp
    rw [← eq]
    refine ⟨(Nat.le_div_iff_mul_le dp).mp (Nat.pow_log_le_self 2 pos.ne'),?_⟩
    have lt := (Nat.div_lt_iff_lt_mul dp).mp
      (Nat.lt_pow_succ_log_self (show 1 < 2 by decide) (h v / d))
    rw [pow_succ',mul_assoc] at lt
    exact lt
  · intro f hf
    rw [total]
    apply sum_subset st
    intro v hv nv
    exact hf v hv (lt_of_not_ge fun le => nv (mem_filter.mpr ⟨hv,le⟩))
  intro f
  rw [total]
  exact sum_le_sum_of_subset st

end Rainbow.Layer
