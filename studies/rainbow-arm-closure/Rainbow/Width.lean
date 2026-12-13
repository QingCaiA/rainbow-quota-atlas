import Rainbow.Scale
import Rainbow.Reserve
open Real Finset
namespace Rainbow.ChainRate
open Cuts
variable {k r u N x : ℕ}

theorem width (h : Regular k) :
    ∃ r u : ℕ, 64 ≤ r ∧ r*r ≤ k ∧ 128*(u:ℝ) ≤ r*(r:ℝ)*log r ∧
      0 < u ∧ k*k ≤ top k r*u ∧ top k r*u ≤ (k*r)*(k*r) ∧
      k*edges u < edges (top k r+u) ∧ ((top k r+u:ℕ):ℝ) ≤ 130*rate k := by
  have kp := h.pos
  let q := unit k
  let r := ⌊16*q⌋₊
  have hq : 512 ≤ q := h.big
  have r1 : 15*q ≤ (r:ℝ) := by
    have : 16*q < r+ (1:ℝ) := Nat.lt_floor_add_one _
    linarith
  have r2 : (r:ℝ) ≤ 16*q := Nat.floor_le (by positivity)
  have hr : 64 ≤ r := by exact_mod_cast (show (64:ℝ) ≤ r by linarith)
  have hk : r*r ≤ k := by
    have high : 512 ≤ q := by
      have : 512 ≤ unit k := h.big
      exact this
    have eq : q^3 ≤ k := h.cube
    exact_mod_cast (show (r:ℝ)*r ≤ k by
      linarith only [eq,mul_le_mul_of_nonneg_left high (sq_nonneg q),
        pow_le_pow_left₀ (by positivity) r2 2,sq_nonneg q])
  have rk : r ≤ k := le_trans (Nat.le_mul_of_pos_right _ (by omega)) hk
  let u := k/r+1
  have ur : u*r ≤ 2*k := by unfold u;rw [Nat.succ_mul];have := Nat.div_mul_le_self k r;omega
  have ur' : k < u*r := by unfold u;rw [Nat.succ_mul]; exact Nat.lt_div_mul_add (by omega)
  have big : k ≤ r^4 := by
    have le : (k:ℝ) ≤ q^4 := by
      have up : log k ≤ q := h.upper
      linarith only [show q^3*log k = k from h.eq,mul_le_mul_of_nonneg_left up (by positivity : 0 ≤ q^3)]
    exact_mod_cast (le.trans (pow_le_pow_left₀ (by positivity) (by linarith : q ≤ (r:ℝ)) 4))
  have usq : u*u ≤ 4*k*(r*r) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < r*r by positivity)
    linarith only [Nat.mul_self_le_mul_self ur,Nat.mul_le_mul_left (4*k) big]
  have uk : u ≤ 2*k := (Nat.le_mul_of_pos_right _ (by omega)).trans ur
  refine ⟨r,u,hr,hk,?_,Nat.succ_pos _,?_,?_,?_,?_⟩
  · have lg := (h.log_bound).trans (mul_le_mul_of_nonneg_left
      (log_le_log (by positivity : 0 < q) (show q ≤ (r:ℝ) by linarith)) (by norm_num))
    have el := h.lower
    have eq : q^3*log k = k := h.eq
    apply le_of_mul_le_mul_right _ (show (0:ℝ)<r by positivity)
    have aux : (u:ℝ)*r ≤ 2*k := by exact_mod_cast ur
    linarith only [aux,eq,mul_le_mul (pow_le_pow_left₀ (by positivity) r1 3) lg
      (by linarith : 0 ≤ log k) (by positivity),Nat.cast_nonneg (α := ℝ) k]
  · unfold top
    linarith only [Nat.mul_le_mul_left k ur'.le,Nat.zero_le (k^2)]
  · unfold top
    linarith only [Nat.mul_le_mul_left k ur,
      Nat.mul_le_mul_left (k*k) (show 16 ≤ r*r by nlinarith)]
  · unfold top
    linarith only [twice (8*k*r+u),Nat.mul_le_mul_left k usq,congrArg (k*·) (twice u),
      Nat.mul_le_mul_left (k*r) (show 1 ≤ k*r by exact Nat.mul_pos kp (by omega)),uk,
      Nat.mul_le_mul_left k (show 1 ≤ r by omega),Nat.zero_le (k*r*u),Nat.zero_le (u*u),
      Nat.zero_le (k*u),show 1 ≤ k*r by exact Nat.mul_pos kp (by omega)]
  · unfold top rate
    push_cast
    change 8*(k:ℝ)*r+u ≤ 130*(k*q)
    linarith only [show (u:ℝ) ≤ 2*k by exact_mod_cast uk,
      mul_le_mul_of_nonneg_left r2 (Nat.cast_nonneg k),
      mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg k)]

end Rainbow.ChainRate
