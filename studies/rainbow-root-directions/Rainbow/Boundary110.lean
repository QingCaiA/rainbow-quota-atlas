import Rainbow.Turn110

open Finset
namespace Rainbow.Directions

noncomputable def row (H : Finset ℕ) (x y : ℕ) :=
  if x ∈ H then (if y ∈ H then 0 else x+1)
  else if y ∈ H then y+1 else min x y + 1

/-- Rectangular capacity alone cannot buy two different direct colours
into a prescribed, disjoint target. Blocking the inner square also kills
all turns at its natural cost. No assertion of robust arms in this example. -/
theorem boundary {t a : ℕ} (large : 12 ≤ t) (wide : 12*t ≤ a) :
    ∃ (H Y : Finset ℕ) (c : ℕ → ℕ → ℕ),
      H.card = 3*t ∧ Y.card = 3*a ∧ Disjoint H Y ∧ (∀ x y, c x y = c y x) ∧
      (∀ i, mass c (H ∪ Y) (insert i {0}) ≤ 2*(t*a)) ∧
      mass c (H ∪ Y) {0} = (3*t)*(3*t-1) ∧
      (∀ x ∈ H, ∀ y ∈ Y, ∀ z ∈ Y, c x y = c x z) ∧ ¬Turn c H Y {0} := by
  let H := range (3*t)
  let Y := Ico (3*t) (3*t+3*a)
  let S := H ∪ Y
  have sh : H.card = 3*t := card_range _
  have sy : Y.card = 3*a := by unfold Y;rw [Nat.card_Ico];omega
  have sep : Disjoint H Y := disjoint_left.mpr fun _ h y =>
    (not_le_of_gt (mem_range.mp h)) (mem_Ico.mp y).1
  have both (x y : ℕ) : row H x y = 0 ↔ x ∈ H ∧ y ∈ H := by
    by_cases l : x ∈ H <;> by_cases r : y ∈ H <;> simp [row,l,r]
  have eq : pairs (row H) S {0} = H.offDiag := by
    ext ⟨x,y⟩
    simp only [mem_pairs,mem_offDiag,mem_singleton,both]
    exact ⟨fun h => ⟨h.2.2.2.1,h.2.2.2.2,h.2.2.1⟩,fun h =>
      ⟨mem_union_left _ h.1,mem_union_left _ h.2.1,h.2.2,h.1,h.2.1⟩⟩
  have num : H.offDiag.card = 3*t*(3*t-1) := by
    rw [offDiag_card,sh,Nat.mul_sub,mul_one]
  refine ⟨H,Y,row H,sh,sy,sep,?_,?_,by unfold mass;rw [eq,num],?_,?_⟩
  · intro x y
    unfold row;split_ifs <;> simp [min_comm]
  · intro i
    let W := ({i-1} ×ˢ S) ∪ (S ×ˢ {i-1})
    have sub : pairs (row H) S (insert i {0}) ⊆ H.offDiag ∪ W := by
      rintro ⟨x,y⟩ m
      obtain ⟨xs,ys,ne,col⟩ := mem_pairs.mp m
      by_cases z : row H x y = 0
      · exact mem_union_left _ (mem_offDiag.mpr ⟨((both x y).mp z).1,((both x y).mp z).2,ne⟩)
      have h := (mem_insert.mp col).resolve_right (fun l => z (mem_singleton.mp l))
      have key : x=i-1 ∨ y=i-1 := by
        unfold row at h z
        rcases le_total x y with l|l <;> split_ifs at h z <;> omega
      apply mem_union_right
      rcases key with u|u
      · exact mem_union_left _ (mem_product.mpr ⟨mem_singleton.mpr u,ys⟩)
      exact mem_union_right _ (mem_product.mpr ⟨xs,mem_singleton.mpr u⟩)
    apply ((card_le_card sub).trans (card_union_le ..)).trans
    have ws : W.card ≤ S.card+S.card := by
      simpa only [card_product,card_singleton,one_mul,mul_one] using
        card_union_le (({i-1} : Finset ℕ) ×ˢ S) (S ×ˢ {i-1})
    have su : S.card = 3*t+3*a := by unfold S;rw [card_union_of_disjoint sep,sh,sy]
    rw [num,Nat.mul_sub,mul_one]
    have p : 3*t ≤ 3*t*(3*t) := Nat.le_mul_of_pos_right _ (by omega)
    have l := Nat.sub_add_cancel p
    linarith only [ws,su,l,Nat.mul_le_mul_left t wide,Nat.mul_le_mul_right a large,
      wide,Nat.zero_le t,Nat.zero_le a]
  · intro x h y m z w
    simp [row,h,disjoint_right.mp sep m,disjoint_right.mp sep w]
  rintro ⟨v,hv,u,hu,_,_,_,_,_,ban,_⟩
  exact ban (mem_singleton.mpr ((both ..).mpr ⟨hv,hu⟩))

end Rainbow.Directions
