import Rainbow.Budget
/-! Split half the labels into two classes. The other half divide the
remaining balance with a one-edge rounding allowance. Adapted from Budget. -/
open Finset
namespace Rainbow.ChainRate
theorem distribute_two (k n a b : ℕ) (ha : a ≤ b) (hk : 1 ≤ k) (hn : 2*k ≤ n) (hb : b ≤ k) :
    ∃ (w : Fin k → ℕ) (B D : Finset (Fin k)),
      (∑ i, w i) = n.choose 2 ∧ (∀ i, w i ≤ n^2/k+1) ∧
      (∀ i ∈ B, w i ≤ b) ∧ (∀ i ∈ D, w i ≤ a) ∧ (k/4)*b ≤ (∑ i ∈ B, w i) ∧
      (∑ i ∈ D, w i) = (k/4)*a := by
  let p := k/2
  obtain ⟨I, _, hI⟩ := exists_subset_card_eq
    (s := (univ : Finset (Fin k))) (n := p) (by simp [p, Nat.div_le_self])
  obtain ⟨D,hd,dcard⟩ := exists_subset_card_eq (s := I) (n := k/4) (by rw [hI];unfold p;omega)
  let B := I \ D
  have bcard : k/4 ≤ B.card := by unfold B;rw [card_sdiff hd,hI];unfold p;omega
  let E := n.choose 2 - (B.card*b+D.card*a)
  let q := k-p
  have hq : 0 < q := by dsimp [p, q]; omega
  have hqk : k ≤ 2*q := by dsimp [p, q]; omega
  have hC : Iᶜ.card = q := by rw [card_compl, Fintype.card_fin, hI]
  obtain ⟨S, hS, hcard⟩ := exists_subset_card_eq
    (s := Iᶜ) (n := E%q) (by rw [hC]; exact (Nat.mod_lt _ hq).le)
  have hE : p*b ≤ n.choose 2 := by
    rw [Nat.choose_two_right, Nat.le_div_iff_mul_le (by decide : 0 < 2)]
    rw [mul_right_comm]
    exact Nat.mul_le_mul (by dsimp [p]; omega) (by omega)
  have hsmall : b ≤ n^2/k := by
    rw [Nat.le_div_iff_mul_le hk, sq]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hlarge : E/q ≤ n^2/k := by
    rw [Nat.le_div_iff_mul_le hk]
    calc
      _ ≤ (E/q)*(2*q) := Nat.mul_le_mul_left _ hqk
      _ = 2*(q*(E/q)) := by ring
      _ ≤ 2*E := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
      _ ≤ 2*(n*(n-1)/2) := by
        rw [← Nat.choose_two_right]
        exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ ≤ n*(n-1) := Nat.mul_div_le _ _
      _ ≤ n^2 := by rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  let w := fun i => if i ∈ D then a else if i ∈ I then b else E/q + if i ∈ S then 1 else 0
  have db : (∑ i ∈ D, w i) = D.card*a := by
    rw [← sum_const_nat (s := D) (f := fun _ => a) (fun _ _ => rfl)]
    exact sum_congr rfl fun i hi => by simp [w,hi]
  have bb : (∑ i ∈ B, w i) = B.card*b := by
    rw [← sum_const_nat (s := B) (f := fun _ => b) (fun _ _ => rfl)]
    exact sum_congr rfl fun i hi => by simp [w,(mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2]
  have both : (∑ i ∈ I, w i) = B.card*b+D.card*a := by
    rw [← bb,← db]
    exact (sum_sdiff hd).symm
  have affordable : B.card*b+D.card*a ≤ n.choose 2 := by
    have cards : B.card+D.card = p := (card_sdiff_add_card_eq_card hd).trans hI
    apply le_trans _ hE
    rw [← cards,add_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ ha) _
  have hrest : (∑ i ∈ Iᶜ, w i) = E := by
    calc
      _ = ∑ i ∈ Iᶜ, (E/q + if i ∈ S then 1 else 0) := by
        exact sum_congr rfl fun i hi => by
          have ni := mem_compl.mp hi
          simp [w,ni,mt (@hd i) ni]
      _ = q*(E/q) + E%q := by
        rw [sum_add_distrib, sum_ite_mem, inter_eq_right.mpr hS]
        simp [hC, hcard]
      _ = E := Nat.div_add_mod _ _
  refine ⟨w,B,D,?_,?_,?_,fun i hi => by simp [w,hi],by rw [bb];exact Nat.mul_le_mul_right _ bcard,by rwa [← dcard]⟩
  · rw [← sum_add_sum_compl I, both, hrest]
    exact Nat.add_sub_of_le affordable
  · intro i
    dsimp [w]
    split_ifs <;> omega
  · intro i hi
    simp [w,(mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2]

end Rainbow.ChainRate
