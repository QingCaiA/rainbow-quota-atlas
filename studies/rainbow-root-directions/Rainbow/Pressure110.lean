import Rainbow.Pruning110
open Finset
namespace Rainbow.Directions
open Long Packing
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S X Y : Finset V} {B : Finset C} {c : V → V → C}
  {q a b A t m d H L R i : ℕ}

noncomputable def radius (H q : ℕ) := 20*(H+1)*(q+1)
noncomputable def side (L R d : ℕ) := scale L R (2*d+3)

lemma product (L R d : ℕ) :
    peak L R d = widthAt L R d * amount L R d 1 ∧
    peak L R d = side L R d ^ 2 ∧ amount L R d 1 = R * side L R d := by
  unfold peak widthAt side amount scale
  simp only [show 2*d+2+2*0=2*d+2 by omega,show 2*d+2+2*1=2*d+4 by omega,mul_pow]
  refine ⟨?_,?_,?_⟩
  · rw [mul_mul_mul_comm L _ L,← pow_add,show 2*d+2+(2*d+4)=4*d+6 by omega,pow_two L]
  · rw [← pow_mul,show (2*d+3)*2=4*d+6 by omega]
  rw [pow_succ R (2*d+3)];ring

lemma sparse (dh : d ≤ H) (pl : 1 ≤ L) (pr : 1 ≤ R) (wide : radius H q ≤ R) :
    2*d*toll (side L R d) q ≤ amount L R d 1 ∧ q+1 ≤ widthAt L R d := by
  let s := side L R d
  have pos : 1 ≤ s := Nat.mul_pos pl (pow_pos pr _)
  have l : q+1 ≤ R := by unfold radius at wide; nlinarith only [wide,Nat.zero_le (H*(q+1)),Nat.zero_le q]
  have y : R ≤ widthAt L R d := by
    have t := Nat.pow_le_pow_right pr (show 1 ≤ 2*d+2+2*0 by omega)
    rw [pow_one] at t
    exact t.trans (Nat.le_mul_of_pos_left _ pl)
  refine ⟨?_,l.trans y⟩
  have b : toll s q ≤ 5*(q+1)*s := by
    unfold toll
    linarith only [Nat.le_mul_of_pos_right (q+1) pos,Nat.zero_le q]
  rw [(product L R d).2.2]
  apply (Nat.mul_le_mul_left _ b).trans
  rw [← mul_assoc]
  apply Nat.mul_le_mul_right
  unfold radius at wide
  linarith only [wide,Nat.mul_le_mul_right (q+1) dh,Nat.zero_le q,Nat.zero_le (d*(q+1))]

/- Charge only the incidence with the affected small colours at level one.
At every other level a vertex-count estimate suffices. -/
set_option maxHeartbeats 800000 in
lemma badCost (pd : 2 ≤ d) (pl : 1 ≤ L) (pr : 1 ≤ R)
    (sn : S.card ≤ scale L R (4*d+4))
    (sc : ∀ u v, c u v = c v u) (cap : ∀ l, mass c S {l} ≤ 2*peak L R d)
    (pi : 1 ≤ i) (small : ∀ l ∈ B, mass c S {l} ≤ 2*amount L R d i)
    (xs : X ⊆ S) (sz : X.card ≤ amount L R d 1)
    (ys : Y ⊆ S) (bad : ∀ v ∈ X, ¬ Reach c S Y v (amount L R d 1) q)
    (large : 4*q ≤ R) :
    (∑ v ∈ X, (nbr c S B v).card) ≤ bulk L R d * amount L R d i := by
  rcases pi.eq_or_lt with e|lt
  · subst i
    let a := amount L R d 1
    let t := widthAt L R d
    have ap := amountPos pl pr d 1
    have le : t ≤ a := amountLe pr _ (Nat.zero_le _)
    have peakCost := (product L R d).1
    have caps : Caps c S B a (peak L R d) :=
      ⟨sc,ap,by rw [peakCost,pow_two];exact Nat.mul_le_mul_right _ le,cap,small⟩
    have h (v) (hv : v ∈ X) : (nbr c S B v).card ≤ 4*q*a := by
      apply (debit caps ys ap peakCost.le small (xs hv) (bad v hv)).trans
      change q+2*q*t+q*a ≤ _
      linarith only [Nat.mul_le_mul_left q le,Nat.le_mul_of_pos_right q ap]
    have room : 4*q*a ≤ bulk L R d := by
      apply (Nat.mul_le_mul_right _ large).trans
      unfold bulk a amount scale
      rw [mul_left_comm,← pow_succ']
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pr (by omega))
    apply (sum_le_sum h).trans
    rw [sum_const,smul_eq_mul,mul_comm]
    exact Nat.mul_le_mul room sz
  have val : (∑ v ∈ X, (nbr c S B v).card) ≤ X.card*S.card := by
    simpa using sum_le_sum (s:=X) (fun v _ => (show (nbr c S B v).card ≤ S.card from card_filter_le ..))
  apply (val.trans (Nat.mul_le_mul sz sn)).trans
  unfold bulk amount
  apply pairMono pr;omega

lemma dropCost (sc : ∀ x y, c x y = c y x) (X D : Finset V) (B : Finset C) :
    mass c S B ≤ mass c (S \ X) B +
      2*(D.card*S.card + ∑ v ∈ X \ D, (nbr c S B v).card) := by
  have sub : S \ (S \ X) ⊆ X := by
    intro x h
    obtain ⟨a,n⟩ := mem_sdiff.mp h
    exact of_not_not fun m => n (mem_sdiff.mpr ⟨a,m⟩)
  apply (mass_drop sc B sdiff_subset).trans
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  apply (sum_le_sum_of_subset sub).trans
  have eq := sum_sdiff (f:=fun v => (nbr c S B v).card) (show X ∩ D ⊆ X from inter_subset_left)
  rw [show X \ (X ∩ D) = X \ D by ext x;simp] at eq
  rw [← eq,add_comm]
  apply Nat.add_le_add_right
  apply (sum_le_sum_of_subset (show X ∩ D ⊆ D from inter_subset_right)).trans
  simpa using sum_le_sum (s:=D) (fun v _ => (show (nbr c S B v).card ≤ S.card from card_filter_le ..))

def Rich (c : V → V → C) (S : Finset V) (H d L R : ℕ) :=
  S.card ≤ scale L R (4*d+4) ∧ (∀ u v, c u v = c v u) ∧
  (∀ l, mass c S {l} ≤ 2*peak L R d) ∧
  ∀ i ≤ d, 1 ≤ i → ∃ B : Finset C, (∀ l ∈ B, mass c S {l} ≤ 2*amount L R d i) ∧
    2*((coefficient H+4)*bulk L R d*amount L R d i) ≤ mass c S B

lemma down (pr : 1 ≤ R) (w : Rich c S H (d+1) L R) :
    Rich c S H d (L*R^4) R ∧ widthAt (L*R^4) R d = amount L R (d+1) 1 := by
  have adj (j : ℕ) : scale (L*R^4) R j = scale L R (4+j) := by unfold scale;rw [mul_assoc,pow_add]
  have eq (i : ℕ) : amount (L*R^4) R d i = amount L R (d+1) (i+1) := by
    unfold amount;rw [adj,show 4+(2*d+2+2*i)=2*(d+1)+2+2*(i+1) by omega]
  refine ⟨⟨by rw [adj,show 4+(4*d+4)=4*(d+1)+4 by omega];exact w.1,w.2.1,?_,?_⟩,eq 0⟩
  · intro i
    apply (w.2.2.1 i).trans
    unfold peak
    rw [mul_pow,← pow_mul,mul_assoc (L^2),← pow_add]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pr (by omega)))
  intro i id _
  rw [eq,show bulk (L*R^4) R d = bulk L R (d+1) by
    unfold bulk;rw [adj,show 4+(4*d+2)=4*(d+1)+2 by omega]]
  exact w.2.2.2 _ (by omega) (by omega)

end Rainbow.Directions
