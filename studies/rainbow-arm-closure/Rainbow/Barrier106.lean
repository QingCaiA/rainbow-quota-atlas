import Rainbow.Classification106

open Finset Filter
namespace Rainbow.Crossing
open Ranks Spectrum Profile Substitution PruneRank
variable {W : Type*} {X : Finset W} {H : W → W → Prop}
    {r i d a b : ℕ} {D : Finset ℕ} {G : ℕ → ℕ → Prop} {P : Profile} {α : ℝ}

lemma linearLimit (lin : Linear X H) (rate' : HasPower X H α) : α ≤ 1 := by
  obtain ⟨M,mp,ev⟩ := lin
  obtain ⟨K,all⟩ := eventually_atTop.mp ev
  apply rate'.le
  refine ⟨rate'.1,(M:ℝ)⁻¹,2,by positivity,by norm_num,K,?_⟩
  intro k hk
  obtain ⟨N,t,low,up⟩ := all k hk
  change Start X H k N at t
  rw [t.eq,Real.rpow_one,inv_mul_eq_div,div_le_iff₀ (by positivity),mul_comm]
  exact ⟨by exact_mod_cast low,by exact_mod_cast up⟩

def Units (X : Finset W) (H : W → W → Prop) (r : ℕ) :=
  ∀ β : ℝ, 1 < β → HasPower X H β → β=power (2*r+1) ∨ β=power (2*r+2)

theorem Units.numerator (u : Units X H r) (ap : 0 < a) (bp : 0 < b)
    (cop : Nat.Coprime a b) (g : HasPower X H (1+(a:ℝ)/b)) :
    a=1 ∧ (b=2*r+1 ∨ b=2*r+2) := by
  have one : 1 < 1+(a:ℝ)/b := by
    have z : 0 < (a:ℝ)/b := by positivity
    linarith
  have step (d : ℕ) (dp : 0 < d) (eq : 1+(a:ℝ)/b = power d) : a=1 ∧ b=d := by
    have ratio := add_left_cancel (show (1:ℝ)+a/b = 1+1/d from eq)
    have m := (div_eq_div_iff (by positivity) (by positivity)).mp ratio
    rw [one_mul] at m
    have z : a*d=b := by exact_mod_cast m
    have v : a ∣ b := ⟨d,z.symm⟩
    have h : a=1 := (Nat.gcd_eq_left v).symm.trans cop
    exact ⟨h,by rw [h,one_mul] at z;exact z.symm⟩
  rcases u _ one g with e|e
  · exact (step _ (by omega : 0 < 2*r+1) e).imp_right Or.inl
  exact (step _ (by omega : 0 < 2*r+2) e).imp_right Or.inr

theorem Units.test (u : Units X H r) : ¬ HasPower X H ((13:ℝ)/11) := by
  rw [show (13:ℝ)/11 = 1+(2:ℕ)/(11:ℕ) by norm_num]
  intro g
  have z := u.numerator (a:=2) (b:=11) (by decide) (by decide) (by decide) g
  omega

theorem obstruction (hr : 2 ≤ r)
    (s : ∀ i j, G i j → G j i) (l : ∀ i, ¬ G i i)
    (marked : Marked P D) (short : P.Bounded r)
    (plan : Plan D G 5 (range P.q)) (ne : D.Nonempty) (full : ∀ a ∈ D, P.Twin r a) :
    Units P.vertices (P.Edge G) r := by
  have rule := Crossing.trichotomy hr s l marked short plan ne full
  intro β hp g
  by_cases forest : Forest D G
  · by_cases few : FewEdges D G
    · exact .inl ((rule.2.1 few).unique.mp g)
    exact .inr ((rule.2.2 forest few).unique.mp g)
  exact (not_lt_of_ge (linearLimit (rule.1 forest) g) hp).elim

theorem unequal (hr : 2 ≤ r)
    (l : ∀ i, ¬ G i i) (marked : Marked P D) (short : P.Bounded r)
    (top : P.Twin r i) (plan : Plan D G 5 (range P.q)) (few : FewEdges D G) :
    Units P.vertices (P.Edge G) r :=
  fun _ _ g => .inl ((longLaw hr l marked short top plan few).unique.mp g)

theorem shortForest (hr : 2 ≤ r)
    (s : ∀ i j, G i j → G j i) (l : ∀ i, ¬ G i i)
    (tree : Forest (range P.q) G)
    (marked : Marked P D) (short : P.Bounded r) (top : P.Twin r i)
    (plan : Plan D G 3 (range P.q)) (full : ∀ a ∈ D, P.Twin r a) :
    Units P.vertices (P.Edge G) r := by
  have rule := Crossing.classify hr s l tree marked short top plan full
  intro β _ g
  by_cases few : FewEdges D G
  · exact .inl ((rule.1 few).unique.mp g)
  exact .inr ((rule.2 few).unique.mp g)

end Rainbow.Crossing
