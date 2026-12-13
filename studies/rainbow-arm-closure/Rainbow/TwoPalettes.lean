import Rainbow.Exchange
import Rainbow.PeelEnds
open Finset
namespace Rainbow.ChainRate
open Layer
variable {V C : Type*} [DecidableEq V] [DecidableEq C] {c : V → V → C}
  {S : Finset V} {B D : Finset C} {h b d A a : ℕ}

noncomputable def cost (h : ℕ) := 4*quadratic (rootRate h) + logarithmic (rootRate h) + 3000

/-- Only 16a rows need be left unpaid. Here a is the actual per-colour
cap and d is the scale at which we apply the local row estimates. -/
theorem account (H : Caps c S D d A) (hh : 3 ≤ h) (bad : ¬ Fork c S h)
    (tiny : ∀ i ∈ D, mass c S {i} ≤ 2*a) (ap : 1 ≤ a) (da : d ≤ A)
    (n : S.card ≤ A) (ns : S.card^2*a ≤ d^4)
    (ds : d^2 ≤ 4*b*a) (logs : (A:ℝ)*(1+Real.log S.card) ≤ (b:ℝ)*a) :
    ∃ U ⊆ abundant c S h, U.card ≤ 16*a ∧
      mass c S D ≤ (cost h - 2560)*b*a + 2*∑ v ∈ U, (nbr c S D v).card := by
  let R := abundant c S h
  let X := S \ R
  have rs : R ⊆ S := fun _ e => (mem_abundant.mp e).1
  have xs : X ⊆ S := sdiff_subset
  have no (v) (hv : v ∈ X) (p : RootSupply c X v h) : False :=
    (mem_sdiff.mp hv).2 (mem_abundant.mpr ⟨xs hv,supply_mono p xs⟩)
  have low := no_roots (H.sub xs Subset.rfl) hh no da
    (fun i hi => (mass_mono xs Subset.rfl).trans (tiny i hi))
    ((card_le_card xs).trans (n.trans H.sq))
    ((Nat.mul_le_mul_right a (Nat.pow_le_pow_left (card_le_card xs) 2)).trans ns)
  obtain ⟨U,ur,size,paid⟩ := peel_ends H hh bad tiny ap (Subset.refl R)
  have drop := mass_drop H.sym D xs
  have eq : S \ X = R := by
    ext v
    simp only [X,mem_sdiff]
    exact ⟨fun p => by by_contra e;exact p.2 ⟨p.1,e⟩,fun e => ⟨rs e,fun p => p.2 e⟩⟩
  rw [eq] at drop
  have lx : (A:ℝ)*(1+Real.log X.card) ≤ (b:ℝ)*a :=
    (mul_le_mul_of_nonneg_left (add_le_add_left (logCard_mono xs) 1) (Nat.cast_nonneg (α:=ℝ) A)).trans logs
  have lr : (A:ℝ)*(1+Real.log R.card) ≤ (b:ℝ)*a :=
    (mul_le_mul_of_nonneg_left (add_le_add_left (logCard_mono rs) 1) (Nat.cast_nonneg (α:=ℝ) A)).trans logs
  refine ⟨U,ur,size,drop.trans ?_⟩
  rw [show cost h - 2560 = 4*quadratic (rootRate h)+logarithmic (rootRate h)+440 by
    unfold cost;omega]
  apply Nat.cast_le (α := ℝ) |>.mp
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  have dr : (d:ℝ)^2 ≤ 4*(b:ℝ)*a := by exact_mod_cast ds
  linarith only [low,paid,lr,mul_le_mul_of_nonneg_left dr
    (by positivity : (0:ℝ) ≤ quadratic (rootRate h)),mul_le_mul_of_nonneg_left lx
    (by positivity : (0:ℝ) ≤ logarithmic (rootRate h)),show (0:ℝ) ≤ b*a by positivity]

/-- An integer certificate for two sizes of small colour classes. -/
structure Sizes (n a b d A : ℕ) : Prop where
  ap : 1 ≤ a
  ab : a ≤ b
  ad : a ≤ d
  ba : b ≤ A
  da : d ≤ A
  cap : A ≤ d^2
  cap' : A ≤ b^2
  order : n ≤ A
  med : n^2*b ≤ b^4
  tiny : n^2*a ≤ d^4
  ds : d^2 ≤ 4*b*a
  width : a*n ≤ b^2
  logs : (A:ℝ)*(1+Real.log n) ≤ (b:ℝ)*a

theorem force_fork (H : Caps c S B b A) (hh : 3 ≤ h)
    (small : ∀ i ∈ D, mass c S {i} ≤ 2*a) (sz : Sizes S.card a b d A)
    (many : cost h*b*b < mass c S B) (many' : cost h*b*a < mass c S D) :
    Fork c S h := by
  classical
  by_contra bad
  let R := abundant c S h
  let T := R.filter fun w => 16*b < (nbr c S B w).card
  have ap := sz.ap
  have bp := H.pos
  have large : 2*a < T.card := by
    obtain ⟨U,ur,us,paid⟩ := account H hh bad H.small bp sz.ba sz.order sz.med
      (show b^2 ≤ 4*b*b by nlinarith) (sz.logs.trans
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr sz.ab) (by positivity)))
    by_contra! few
    have p (v : V) (_ : v ∈ U) :
        (nbr c S B v).card ≤ 16*b + if 16*b < (nbr c S B v).card then S.card else 0 := by
      have e : (nbr c S B v).card ≤ S.card := card_filter_le _ _
      split <;> omega
    have rows := sum_le_sum p
    rw [sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at rows
    have lim : (U.filter fun w => 16*b < (nbr c S B w).card).card ≤ 2*a :=
      (card_le_card (filter_subset_filter _ ur)).trans few
    rw [show cost h - 2560 = 4*quadratic (rootRate h)+logarithmic (rootRate h)+440 by
      unfold cost;omega] at paid
    unfold cost at many
    linarith only [paid,many,rows,Nat.mul_le_mul_right (16*b) us,
      Nat.mul_le_mul_right S.card lim,sz.width,Nat.zero_le (b^2)]
  have K : Caps c S D b A := ⟨H.sym,bp,H.sq,H.all,fun i hi =>
    (small i hi).trans (Nat.mul_le_mul_left _ sz.ab)⟩
  have K' : Caps c S D d A := ⟨H.sym,ap.trans sz.ad,sz.cap,H.all,fun i hi =>
    (small i hi).trans (Nat.mul_le_mul_left _ sz.ad)⟩
  obtain ⟨U,ur,us,paid⟩ := account K' hh bad small ap sz.da sz.order sz.tiny sz.ds sz.logs
  have rows : (∑ v ∈ U, (nbr c S D v).card) ≤ 16*a*(80*b) :=
    (sum_le_sum (s := U) (fun v hv => exchange H K hh bad small
      (show T ⊆ R from filter_subset _ _) (fun _ hw => (mem_filter.mp hw).2)
      large (ur hv))).trans (by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ us)
  rw [show cost h - 2560 = 4*quadratic (rootRate h)+logarithmic (rootRate h)+440 by
    unfold cost;omega] at paid
  unfold cost at many'
  linarith only [paid,many',rows]
end Rainbow.ChainRate
