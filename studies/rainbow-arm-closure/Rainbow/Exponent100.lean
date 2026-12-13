import Rainbow.Separation100

/-! Exponents as real numbers. A decorated subdivision effects
a fractional-linear step, but this class cannot generate all rationals. -/
open Filter Finset
namespace Rainbow.Substitution
open Spectrum Ranks ChainRate
variable {W : Type*} {T : Finset W} {J : W → W → Prop}
    {d r q t : ℕ} {P : Profile} {G : ℕ → ℕ → Prop} {D : Finset ℕ}
    {α β : ℝ}

def HasPower (T : Finset W) (J : W → W → Prop) (α : ℝ) :=
  (∀ k, 1 ≤ k → Start T J k (start T J k)) ∧
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ K : ℕ, ∀ k ≥ K,
      c*(k:ℝ)^α ≤ start T J k ∧ (start T J k:ℝ) ≤ C*(k:ℝ)^α

lemma HasPower.le (a : HasPower T J α) (b : HasPower T J β) : α ≤ β := by
  obtain ⟨c,_,cp,_,I,low⟩ := a.2
  obtain ⟨_,C,_,_,K,high⟩ := b.2
  by_contra! lt
  have g : Tendsto (fun k : ℕ => (k:ℝ)^(α-β)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr lt)).comp tendsto_natCast_atTop_atTop
  obtain ⟨k,h,i,l,m⟩ := ((g.eventually (eventually_gt_atTop (C/c))).and
    ((eventually_ge_atTop I).and ((eventually_ge_atTop K).and (eventually_ge_atTop 1)))).exists
  have p : 0 < (k:ℝ) := by positivity
  have z := mul_lt_mul_of_pos_right ((div_lt_iff₀ cp).mp h) (Real.rpow_pos_of_pos p β)
  rw [mul_comm _ c,mul_assoc,← Real.rpow_add p,sub_add_cancel] at z
  exact (not_lt_of_ge ((low k i).1.trans (high k l).2)) z

theorem Exact.unique (e : Exact T J d) : HasPower T J α ↔ α = power d := by
  have a : HasPower T J (power d) := e
  exact ⟨fun b => le_antisymm (b.le a) (a.le b),fun h => h.symm ▸ a⟩

theorem denominator (hr : 2 ≤ r) (s : ∀ i j, G i j → G j i) (l : ∀ i, ¬ G i i)
    (tree : Forest (range P.q) G) (f : Frame P G (range P.q) D r)
    (rate : HasPower P.vertices (P.Edge G) α) :
    ∃ d : ℕ, (d=2*r+1 ∨ d=2*r+2) ∧ 5 ≤ d ∧ (α-1)*d=1 := by
  have rule := classify hr s l tree f
  obtain ⟨d,h,e⟩ : ∃ d : ℕ, (d=2*r+1 ∨ d=2*r+2) ∧ Exact P.vertices (P.Edge G) d := by
    by_cases few : FewEdges D G
    · exact ⟨_,.inl rfl,rule.1 few⟩
    exact ⟨_,.inr rfl,rule.2 few⟩
  have p : 0 < d := by omega
  refine ⟨d,h,by omega,?_⟩
  rw [e.unique.mp rate,power,add_sub_cancel_left,div_mul_cancel₀ _ (by positivity)]

theorem excluded (hr : 2 ≤ r) (s : ∀ i j, G i j → G j i) (l : ∀ i, ¬ G i i)
    (tree : Forest (range P.q) G) (f : Frame P G (range P.q) D r) :
    ¬ HasPower P.vertices (P.Edge G) ((13:ℝ)/11) := by
  intro rate
  obtain ⟨d,_,_,eq⟩ := denominator hr s l tree f rate
  have t : 2*d=11 := by exact_mod_cast (show (2:ℝ)*d=11 by linarith only [eq])
  omega

lemma reciprocalStep (hd : 1 ≤ d) : power (d+1) = 2-1/power d := by
  have pos : 0 < (d:ℝ) := by positivity
  unfold power
  push_cast
  field_simp
  ring

/-- Replacing the single bridge by any positive number of marked
internal vertices advances the denominator by one. -/
theorem successor (hq : 3 ≤ q) (hr : 2 ≤ r) (ht : t ≤ r) :
    HasPower (bundle 2 r t).vertices ((bundle 2 r t).Edge line) (power (2*r+1)) ∧
    HasPower (bundle q r t).vertices ((bundle q r t).Edge line) (2-1/power (2*r+1)) ∧
    Tendsto (fun k => (value q r t k:ℝ)/value 2 r t k) atTop (nhds 0) := by
  refine ⟨oddPath hr ht,?_,subdivide hq hr ht⟩
  rw [← reciprocalStep (by omega : 1 ≤ 2*r+1)]
  exact evenPath hq hr ht

end Rainbow.Substitution
