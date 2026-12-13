import Rainbow.Results

open Filter Finset Real
namespace Rainbow.ChainRate
variable {W : Type*} {X : Finset W} {G : W → W → Prop}

/-- Both comparisons hold for the same least threshold and for all
sufficiently large palette sizes, with an arbitrary fixed multiplier. -/
theorem between (ord : Order X G) (M : ℝ) (hm : 0 ≤ M) :
    ∀ᶠ k : ℕ in atTop, ∃ N : ℕ, IsLeast {n | Graph.Universal X G k n} N ∧
      M*k < (N:ℝ) ∧ M*N < (k:ℝ)^((4:ℝ)/3) := by
  obtain ⟨L,pl,ev⟩ := ord
  have logs : Tendsto (fun k : ℕ => log k) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [regular,ev,logs.eventually (eventually_ge_atTop (M*L)),
    logs.eventually (eventually_gt_atTop ((131*M)^3))] with k h e lg lb
  obtain ⟨N,p,lo,up⟩ := e
  refine ⟨N,p,lt_of_le_of_lt ?_ lo,lt_of_le_of_lt (mul_le_mul_of_nonneg_left up hm) ?_⟩
  · rw [le_div_iff₀ (by positivity : (0:ℝ) < L)]
    unfold rate
    linarith only [mul_le_mul_of_nonneg_left (lg.trans h.upper) (Nat.cast_nonneg k)]
  have kp := h.pos
  have hp : 0 < rate k := by linarith only [h.one]
  have eq : rate k ^ 3 * log k = (k:ℝ)^4 := by
    unfold rate
    rw [mul_pow,mul_assoc,h.eq]
    ring
  apply lt_of_not_ge
  intro rev
  have s := pow_le_pow_left₀ (by positivity) rev 3
  rw [← Real.rpow_mul_natCast (by positivity),
    show (4:ℝ)/3 * (↑(3:ℕ):ℝ) = (↑(4:ℕ):ℝ) by norm_num,Real.rpow_natCast] at s
  linarith only [eq,s,mul_lt_mul_of_pos_left lb (by positivity : 0 < rate k ^ 3)]

theorem chain_between (M : ℝ) (hm : 0 ≤ M) :
    ∀ᶠ k : ℕ in atTop, ∃ N : ℕ, IsLeast {n | Graph.Universal univ Graph.Chain k n} N ∧
      M*k < (N:ℝ) ∧ M*N < (k:ℝ)^((4:ℝ)/3) :=
  between (family_order chain_member) M hm

/-- Chains of m triangles, each new triangle meeting the previous one at
its last vertex. The ambient type is ℕ but the vertex set is finite. -/
def loose (m x y : ℕ) : Prop :=
  x ≠ y ∧ ∃ i < m, 2*i ≤ x ∧ x ≤ 2*i+2 ∧ 2*i ≤ y ∧ y ≤ 2*i+2

theorem loose_contains {m : ℕ} (hm : 3 ≤ m) :
    Contains (range (2*m+1)) (loose m) := by
  refine ⟨Fin.val,fun _ _ e => Fin.ext e,fun i => mem_range.mpr (by omega),?_⟩
  intro x y xy
  refine ⟨fun e => xy.1 (Fin.ext e),?_⟩
  rcases xy.2 with a | a | a
  · exact ⟨0,by omega,by omega,by omega,by omega,by omega⟩
  · exact ⟨1,by omega,by omega,by omega,by omega,by omega⟩
  · exact ⟨2,by omega,by omega,by omega,by omega,by omega⟩

theorem longer : ∀ᶠ k : ℕ in atTop, ∀ m : ℕ, 3 ≤ m → ∃ N : ℕ,
    IsLeast {n | Graph.Universal (range (2*m+1)) (loose m) k n} N ∧ (N:ℝ) ≤ 131*rate k := by
  filter_upwards [regular] with k h
  exact fun _ hm => obstruction h (.inl (loose_contains hm))

end Rainbow.ChainRate
