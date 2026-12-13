import Rainbow.Law111

/-! A necessary condition applying to a graph with no chosen decomposition.
At the adjacent integer denominators, the upper and lower certificates
are ruled out in opposite directions. -/
open Finset Filter
namespace Rainbow.ArmClosure
open Ranks PruneRank Spectrum Profile
open Substitution (Exact HasPower power)
variable {W : Type*} {X : Finset W} {H : W → W → Prop}
    {a b d r : ℕ} {α C : ℝ}

theorem above (rate : HasPower X H α) (up : Upper X H d C) : α ≤ power d := by
  obtain ⟨c,_,cp,_,K,low⟩ := rate.2
  by_contra! lt
  have g : Tendsto (fun k : ℕ => (k:ℝ)^(α-power d)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr lt)).comp tendsto_natCast_atTop_atTop
  obtain ⟨k,h,i,m⟩ := ((g.eventually (eventually_gt_atTop (C/c))).and
    ((eventually_ge_atTop K).and (eventually_ge_atTop 1))).exists
  have p : 0 < (k:ℝ) := by positivity
  have z := mul_lt_mul_of_pos_right ((div_lt_iff₀ cp).mp h) (Real.rpow_pos_of_pos p (power d))
  rw [mul_comm _ c,mul_assoc,← Real.rpow_add p,sub_add_cancel] at z
  obtain ⟨N,hN,bound⟩ := up _ m
  rw [← hN.eq] at bound
  exact not_lt_of_ge ((low k i).1.trans bound) z

theorem below (rate : HasPower X H α) (force : Forced X H d) : power d ≤ α := by
  obtain ⟨_,C,_,_,K,high⟩ := rate.2
  obtain ⟨M,mp,low⟩ := force.lower
  by_contra! lt
  have g : Tendsto (fun k : ℕ => (k:ℝ)^(power d-α)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr lt)).comp tendsto_natCast_atTop_atTop
  obtain ⟨k,h,i,m,t⟩ := ((g.eventually (eventually_gt_atTop (C*M))).and
    ((eventually_ge_atTop K).and ((eventually_ge_atTop 1).and low))).exists
  have p : 0 < (k:ℝ) := by positivity
  have z := mul_lt_mul_of_pos_right h (Real.rpow_pos_of_pos p α)
  rw [mul_assoc,← Real.rpow_add p,sub_add_cancel,mul_comm (M:ℝ),← mul_assoc] at z
  have bad := t _ (rate.1 k m).1
  exact not_lt_of_ge (((div_lt_iff₀ (by positivity : (0:ℝ)<M)).mp bad).le.trans
    (mul_le_mul_of_nonneg_right (high k i).2 (by positivity))) z

def Cut (X : Finset W) (H : W → W → Prop) (d : ℕ) :=
  (∃ r : ℕ, 2 ≤ r ∧ d=2*r+1 ∧ Obstruction X H (r-2) False) ∨
  (∃ r : ℕ, 1 ≤ r ∧ d=2*r+2 ∧ Obstruction X H (r-1) True)

def Cover (X : Finset W) (H : W → W → Prop) (d : ℕ) :=
  ∃ (P : Profile) (G : ℕ → ℕ → Prop) (D : Finset ℕ) (r : ℕ),
    (∀ i j, G i j → G j i) ∧ (∀ i, ¬G i i) ∧ Network P G D r ∧ Inside X H P.vertices (P.Edge G) ∧
    ((2 ≤ r ∧ d=2*r+1 ∧ FewEdges D G) ∨ (1 ≤ r ∧ d=2*r+2 ∧ Forest D G))

theorem Cut.bound (sym : ∀ i j, H i j → H j i) (loop : ∀ i, ¬H i i)
    (test : Cut X H d) : ∃ C : ℝ, Upper X H d C := by
  rcases test with ⟨_,hr,rfl,h⟩|⟨_,hr,rfl,h⟩
  · exact ⟨_,oddUpper hr sym loop h⟩
  exact ⟨_,evenUpper hr sym loop h⟩

theorem Cover.forced (test : Cover X H d) : Forced X H d := by
  obtain ⟨P,G,D,r,s,l,net,f,h⟩ := test
  rcases h with ⟨hr,rfl,few⟩|⟨hr,rfl,tree⟩
  · exact (forceOdd hr s l net few).subgraph f
  exact (forceEven hr s l net tree).subgraph f

theorem interval (sym : ∀ i j, H i j → H j i) (loop : ∀ i, ¬H i i)
    (rate : HasPower X H α) (lo : power (d+1) < α) (hi : α < power d) :
    ¬Cut X H (d+1) ∧ ¬Cover X H d := by
  refine ⟨?_,fun t => not_le_of_gt hi (below rate t.forced)⟩
  intro test
  obtain ⟨_,up⟩ := test.bound sym loop
  exact not_le_of_gt lo (above rate up)

theorem sandwich (sym : ∀ i j, H i j → H j i) (loop : ∀ i, ¬H i i)
    (high : Cut X H d) (low : Cover X H d) : Exact X H d := by
  rcases high with ⟨_,hr,rfl,h⟩|⟨_,hr,rfl,h⟩
  · exact finish (by positivity) (oddUpper hr sym loop h) low.forced
  exact finish (by positivity) (evenUpper hr sym loop h) low.forced

lemma bracket (ha : 1 < a) (ab : a ≤ b) (cop : Nat.Coprime a b) :
    power (b/a+1) < 1+(a:ℝ)/b ∧ 1+(a:ℝ)/b < power (b/a) := by
  have bp : 0 < b := by omega
  have ap : 0 < a := by omega
  have dp : 0 < b/a := Nat.div_pos ab ap
  have lo : b < a*(b/a+1) := by
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul ap).mp (Nat.lt_succ_self _)
  have hi : a*(b/a) < b := by
    apply lt_of_le_of_ne (Nat.mul_div_le b a)
    intro e
    have dv : a ∣ b := ⟨_,e.symm⟩
    exact (Nat.ne_of_gt ha) ((Nat.gcd_eq_left dv).symm.trans cop)
  unfold power
  constructor
  · apply add_lt_add_left
    rw [div_lt_div_iff₀ (by positivity) (by positivity),one_mul]
    exact_mod_cast lo
  apply add_lt_add_left
  rw [div_lt_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast hi

theorem necessary (sym : ∀ i j, H i j → H j i) (loop : ∀ i, ¬H i i)
    (ha : 1 < a) (ab : a ≤ b) (cop : Nat.Coprime a b)
    (rate : HasPower X H (1+(a:ℝ)/b)) :
    ¬Cut X H (b/a+1) ∧ ¬Cover X H (b/a) :=
  interval sym loop rate (bracket ha ab cop).1 (bracket ha ab cop).2

end Rainbow.ArmClosure
