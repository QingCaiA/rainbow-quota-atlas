import Rainbow.Double

/-!
# Short colour lists with exceptional pairs

An ordinary pair has its colour on both endpoint lists. For a colour
listed at m vertices we count at most 2bm ordered pairs, using both the
global cap and the number of available endpoints. Each exceptional pair
is charged to a vertex which lists the other endpoint as exceptional.
-/

open Finset
namespace Rainbow
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T : Finset V} {c : V → V → C} {B : Finset C} {b A q d : ℕ}

theorem sparse_lists (H : Caps c S B b A) (sub : T ⊆ S)
    (L : V → Finset C) (E : V → Finset V)
    (size : ∀ y ∈ T, (L y).card ≤ q) (few : ∀ y ∈ T, (E y).card ≤ d)
    (hit : ∀ y ∈ T, ∀ z ∈ T, y ≠ z → z ∉ E y → y ∉ E z → c y z ∈ L y) :
    T.card ≤ 1 + 2*d + 2*q*b := by
  by_cases hz : T.card = 0
  · omega
  let I := T.biUnion L
  let U := fun i : C => T.filter fun y => i ∈ L y
  let P := I.biUnion fun i => pairs c (U i) {i}
  let X := T.biUnion fun y => (E y).image (Prod.mk y)
  let D := T.image fun y => (y,y)
  have listed : (∑ i ∈ I, (U i).card) ≤ T.card*q := by
    calc
      _ = ∑ y ∈ T, (I.filter fun i => i ∈ L y).card := by
        simp only [U,card_eq_sum_ones,sum_filter]
        rw [sum_comm]
      _ ≤ ∑ _y ∈ T, q := by
        apply sum_le_sum
        intro y hy
        exact (card_le_card fun _ hi => (mem_filter.mp hi).2).trans (size y hy)
      _ = _ := by simp
  have ordinary : P.card ≤ 2*b*(T.card*q) := by
    calc
      _ ≤ ∑ i ∈ I, mass c (U i) {i} := card_biUnion_le
      _ ≤ ∑ i ∈ I, 2*b*(U i).card := by
        apply sum_le_sum
        intro i _
        rcases le_total (U i).card b with h|h
        · nlinarith only [mass_le c (U i) {i}, Nat.mul_le_mul_right (U i).card h,
            Nat.zero_le (b*(U i).card)]
        · have cap := (H.sub ((filter_subset _ T).trans sub : U i ⊆ S) Subset.rfl).all i
          nlinarith only [cap,H.sq,Nat.mul_le_mul_left b h]
      _ ≤ _ := by rw [← mul_sum]; exact Nat.mul_le_mul_left _ listed
  have exceptional : X.card ≤ T.card*d :=
    card_biUnion_le_card_mul T _ d fun y hy => card_image_le.trans (few y hy)
  have cover : T ×ˢ T ⊆ D ∪ (X ∪ X.image Prod.swap) ∪ P := by
    rintro ⟨y,z⟩ hyz
    obtain ⟨hy,hz⟩ := mem_product.mp hyz
    by_cases eq : y = z
    · subst z
      exact mem_union_left _ (mem_union_left _ (mem_image_of_mem _ hy))
    by_cases yz : z ∈ E y
    · exact mem_union_left _ (mem_union_right _ (mem_union_left _
        (mem_biUnion.mpr ⟨y,hy,mem_image_of_mem _ yz⟩)))
    by_cases zy : y ∈ E z
    · have h : (z,y) ∈ X := mem_biUnion.mpr ⟨z,hz,mem_image_of_mem _ zy⟩
      exact mem_union_left _ (mem_union_right _ (mem_union_right _
        (mem_image.mpr ⟨(z,y),h,rfl⟩)))
    have a := hit y hy z hz eq yz zy
    have e : c y z ∈ L z := by rw [H.sym y z]; exact hit z hz y hy (Ne.symm eq) zy yz
    exact mem_union_right _ (mem_biUnion.mpr ⟨c y z,mem_biUnion.mpr ⟨y,hy,a⟩,
      mem_pairs.mpr ⟨mem_filter.mpr ⟨hy,a⟩,mem_filter.mpr ⟨hz,e⟩,eq,mem_singleton_self _⟩⟩)
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.pos_of_ne_zero hz)
  calc
    T.card*T.card = (T ×ˢ T).card := (card_product _ _).symm
    _ ≤ _ := card_le_card cover
    _ ≤ T.card + (T.card*d + T.card*d) + 2*b*(T.card*q) := by
      apply (card_union_le _ _).trans
      refine Nat.add_le_add ?_ ordinary
      apply (card_union_le _ _).trans
      refine Nat.add_le_add card_image_le ?_
      exact (card_union_le _ _).trans
        (Nat.add_le_add exceptional (card_image_le.trans exceptional))
    _ = T.card * (1 + 2*d + 2*q*b) := by ring

end Rainbow
