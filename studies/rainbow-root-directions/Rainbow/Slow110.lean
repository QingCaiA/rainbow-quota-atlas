import Rainbow.Scales110

open Filter Real
namespace Rainbow.Directions
variable {p : Pattern}

noncomputable def budgetOf (L : ℕ → ℝ) (k : ℕ) := ⌊L k⌋₊-1

set_option maxHeartbeats 900000

/-- The target stays fixed. The number of colour classes that may be
discarded after realization varies with k. -/
theorem slow (valid : Valid p) (L : ℕ → ℝ) (high : Tendsto L atTop atTop)
    (small : ∀ᶠ k in atTop, L k ≤ log (k:ℝ)) :
    ∀ᶠ k : ℕ in atTop,
      let a := Packing.exponent p.double p.r
      let g := start p 1 k 0 (budgetOf L k)
      IsLeast {N | Tail p 1 k 0 (budgetOf L k) N} g ∧
      (k:ℝ)^(a+1) < (unit p:ℝ)*L k*(g:ℝ)^a ∧
      L k*(g:ℝ)^a ≤ 2*(multiplier p:ℝ)^a*(k:ℝ)^(a+1) := by
  have logT : Tendsto (fun i : ℕ => log i) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have lim : Tendsto (fun i : ℕ => (i:ℝ)/log i) atTop atTop := by
    refine ((tendsto_exp_div_pow_atTop 1).comp logT).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with i hi
    simp only [Function.comp_apply,exp_log (Nat.cast_pos.mpr hi),pow_one]
  filter_upwards [eventually_ge_atTop (dilation p^(2*p.r)),eventually_ge_atTop 1,
    high.eventually (eventually_ge_atTop 2),small,lim.eventually (eventually_ge_atTop (unit p:ℝ))]
    with k big hk lp bound enough
  let s := 1+budgetOf L k
  have two : 2 ≤ ⌊L k⌋₊ := Nat.le_floor (by simpa using lp)
  have eq : s = ⌊L k⌋₊ := by unfold s budgetOf;omega
  have sp : 2 ≤ s := by omega
  have x : (s:ℝ) ≤ L k := by rw [eq];exact Nat.floor_le (by linarith)
  have y : L k ≤ 2*(s:ℝ) := by
    have f : L k < (s:ℝ)+1 := by rw [eq];exact Nat.lt_floor_add_one _
    have z : (2:ℝ) ≤ s := by exact_mod_cast sp
    linarith
  have pay : unit p*s ≤ k := by
    have w := (mul_le_mul_of_nonneg_left (x.trans bound) (by positivity : 0 ≤ (unit p:ℝ))).trans
      ((le_div_iff₀ (by linarith : 0 < log (k:ℝ))).mp enough)
    exact_mod_cast w
  have h := coloursOnly valid (le_refl 1) big (f:=budgetOf L k) pay
  let g := start p 1 k 0 (budgetOf L k)
  let a := Packing.exponent p.double p.r
  have same : power p s = a := by simp [a,power,Mode,sp]
  change k^(power p s+1) < unit p*s*g^power p s ∧ s*g^power p s ≤
    multiplier p^power p s*k^(power p s+1) at h
  rw [same] at h
  have l : (k:ℝ)^(a+1) < (unit p:ℝ)*s*(g:ℝ)^a := by exact_mod_cast h.1
  have u : (s:ℝ)*(g:ℝ)^a ≤ (multiplier p:ℝ)^a*(k:ℝ)^(a+1) := by exact_mod_cast h.2
  refine ⟨starts valid le_rfl hk _ _,l.trans_le
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left x (Nat.cast_nonneg _)) (pow_nonneg (Nat.cast_nonneg _) _)),?_⟩
  apply (mul_le_mul_of_nonneg_right y (pow_nonneg (Nat.cast_nonneg g) a : 0 ≤ (g:ℝ)^a)).trans
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left u (by norm_num)

theorem logs (valid : Valid p) :
    ∀ᶠ k : ℕ in atTop,
      let a := Packing.exponent p.double p.r
      let g := start p 1 k 0 (budgetOf (fun i => log i) k)
      (k:ℝ)^(a+1) < (unit p:ℝ)*log k*(g:ℝ)^a ∧
      log k*(g:ℝ)^a ≤ 2*(multiplier p:ℝ)^a*(k:ℝ)^(a+1) := by
  have logT : Tendsto (fun i : ℕ => log i) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  exact (slow valid _ logT (Eventually.of_forall fun _ => le_rfl)).mono fun _ h => h.2

theorem iterated (valid : Valid p) :
    ∀ᶠ k : ℕ in atTop,
      let a := Packing.exponent p.double p.r
      let g := start p 1 k 0 (budgetOf (fun i => log (log i)) k)
      (k:ℝ)^(a+1) < (unit p:ℝ)*log (log k)*(g:ℝ)^a ∧
      log (log k)*(g:ℝ)^a ≤ 2*(multiplier p:ℝ)^a*(k:ℝ)^(a+1) := by
  have logT : Tendsto (fun i : ℕ => log i) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have high : Tendsto (fun i : ℕ => log (log i)) atTop atTop := tendsto_log_atTop.comp logT
  have small : ∀ᶠ k : ℕ in atTop, log (log k) ≤ log k := by
    filter_upwards [logT.eventually (eventually_gt_atTop 0)] with k h
    linarith only [log_le_sub_one_of_pos h]
  exact (slow valid _ high small).mono fun _ h => h.2

end Rainbow.Directions
