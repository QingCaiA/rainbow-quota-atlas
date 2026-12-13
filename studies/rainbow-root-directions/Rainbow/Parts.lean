import Rainbow.LongCore0

/-! Assign an arbitrary list of multiplicities to a rectangle.
A row has at most two colours. Rows and columns have independent labels. -/

open Finset
namespace Rainbow.Rectangle
open Cuts

variable {k : ℕ}

noncomputable def live (w : Money k) : Finset (Fin k) := univ.filter fun i => 0 < w i

theorem mem_live {w : Money k} {i : Fin k} : i ∈ live w ↔ 0 < w i := by
  simp [live]

theorem total_live (w : Money k) : (∑ i ∈ live w, w i) = ∑ i, w i :=
  sum_subset (subset_univ _) (by
    intro i _ h
    exact Nat.eq_zero_of_not_pos (mt mem_live.mpr h))

/-- Consume one row of width q, keeping at most m active labels. -/
theorem debit {w : Money k} {m q : ℕ} (hq : 0 < q)
    (hw : (∑ i, w i) = (m+1)*q) (hn : (live w).card ≤ m+1) :
    ∃ (i j : Fin k) (d : ℕ) (v : Money k), d ≤ q ∧
      (∑ a, v a) = m*q ∧ (live v).card ≤ m ∧
      ∀ a, w a = v a + (if a = i then d else 0) + (if a = j then q-d else 0) := by
  have pay : ∃ j ∈ live w, q ≤ w j := by
    by_contra! bad
    have ht : (∑ i ∈ live w, w i) ≤ ∑ _i ∈ live w, (q-1) :=
      sum_le_sum fun i hi => by have := bad i hi; omega
    rw [total_live, hw, sum_const, smul_eq_mul] at ht
    have := ht.trans (Nat.mul_le_mul_right _ hn)
    exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_left
      (show q-1 < q by omega) (show 0 < m+1 by omega))) this
  obtain ⟨j,hj,large⟩ := pay
  by_cases small : ∃ i ∈ live w, w i < q
  · obtain ⟨i,hi,lt⟩ := small
    have ne : i ≠ j := by rintro rfl; omega
    let u := spend w i (w i)
    have ok : q-w i ≤ u j := by simp [u,spend,ne.symm]; omega
    let v := spend u j (q-w i)
    refine ⟨i,j,w i,v,lt.le,?_,?_,?_⟩
    · have hu : (∑ a, u a) + w i = ∑ a, w a := spent le_rfl
      have hv : (∑ a, v a) + (q-w i) = ∑ a, u a := spent ok
      rw [Nat.succ_mul] at hw
      omega
    · have sub : live v ⊆ (live w).erase i := by
        intro a ha
        have pos := mem_live.mp ha
        have up : 0 < u a := lt_of_lt_of_le pos (Nat.sub_le _ _)
        refine mem_erase.mpr ⟨?_,mem_live.mpr (up.trans_le (Nat.sub_le _ _))⟩
        rintro rfl
        simp [u,spend] at up
      have := card_le_card sub
      have := card_erase_add_one hi
      omega
    · intro a
      have hu : u a + (if a = i then w i else 0) = w a := refund le_rfl a
      have hv : v a + (if a = j then q-w i else 0) = u a := refund ok a
      omega
  · push_neg at small
    let v := spend w j q
    refine ⟨j,j,q,v,le_rfl,?_,?_,?_⟩
    · have hv : (∑ a, v a) + q = ∑ a, w a := spent large
      rw [Nat.succ_mul] at hw
      omega
    · have few : live v ⊆ live w :=
        fun _ h => mem_live.mpr ((mem_live.mp h).trans_le (Nat.sub_le _ _))
      by_contra! bad
      have eq : live v = live w :=
        eq_of_subset_of_card_le few (by omega)
      have more : (∑ _i ∈ live w, q) < ∑ i ∈ live w, w i := by
        apply sum_lt_sum small
        have hjv : j ∈ live v := eq.symm ▸ hj
        have pos := mem_live.mp hjv
        simp [v,spend] at pos
        exact ⟨j,hj,pos⟩
      have num : (live w).card = m+1 := by have := card_le_card few; omega
      rw [total_live,hw,sum_const,smul_eq_mul,num] at more
      exact lt_irrefl _ more
    · intro a
      simpa only [Nat.sub_self,ite_self,add_zero] using (refund large a).symm

end Rainbow.Rectangle
