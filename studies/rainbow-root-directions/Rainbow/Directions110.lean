import Rainbow.LongCore1

open Finset
namespace Rainbow.Directions
open Long Nested
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S X Y Z T : Finset V} {B F : Finset C} {c : V → V → C}
  {x z : V} {q a b A t m : ℕ}

/-- The request may be chosen after the starting vertex. Only intermediate
vertices pay the vertex blacklist. The client supplies eligible endpoints. -/
def Reach (c : V → V → C) (S Y : Finset V) (x : V) (a q : ℕ) :=
  ∀ Z ⊆ Y, 2*a < Z.card → x ∉ Z →
  ∀ U : Finset V, ∀ F : Finset C, U.card ≤ q → F.card ≤ q →
    ∃ z ∈ S, ∃ y ∈ Z, x ≠ z ∧ z ≠ y ∧ z ∉ U ∧ c x z ∉ F ∧ c z y ∉ F ∧ c x z ≠ c z y

lemma blocked (cap : Caps c S B b A) (ys : Y ⊆ S) (ap : 0 < a) (price : A ≤ t*a)
    (fail : ¬ Reach c S Y x a q) :
    ∃ (E : Finset V) (F : Finset C), E.card ≤ q+2*q*t ∧ F.card ≤ q ∧
      ∀ z ∈ S, x ≠ z → z ∉ E → c x z ∉ F → a < (nbr c Y {c x z} z).card := by
  unfold Reach at fail
  push_neg at fail
  obtain ⟨Z,zy,big,_,U,F,u,f,miss⟩ := fail
  let D := S.filter fun z => a ≤ (nbr c S F z).card
  have sz : D.card ≤ 2*q*t := by
    apply le_of_mul_le_mul_right _ ap
    calc
      D.card*a = ∑ _z ∈ D, a := by simp
      _ ≤ ∑ z ∈ D, (nbr c S F z).card := sum_le_sum fun _ h => (mem_filter.mp h).2
      _ ≤ mass c S F := by rw [mass_rows];exact sum_le_sum_of_subset (filter_subset ..)
      _ ≤ F.card*(2*A) := mass_bound _ _ _ _ (fun i _ => cap.all i)
      _ ≤ 2*q*t*a := by
        have := Nat.mul_le_mul f price
        linarith only [this]
  refine ⟨U ∪ D,F,(card_union_le ..).trans (Nat.add_le_add u sz),f,?_⟩
  intro z hz ne out free
  simp only [mem_union,not_or] at out
  have low : (nbr c S F z).card < a := lt_of_not_ge fun h => out.2 (mem_filter.mpr ⟨hz,h⟩)
  have sub : Z ⊆ insert z (nbr c S F z ∪ nbr c Y {c x z} z) := by
    intro y hy
    by_cases e : z=y
    · exact mem_insert.mpr (.inl e.symm)
    apply mem_insert_of_mem
    by_cases p : c z y ∈ F
    · exact mem_union_left _ (mem_nbr.mpr ⟨ys (zy hy),e,p⟩)
    exact mem_union_right _ (mem_nbr.mpr ⟨zy hy,e,mem_singleton.mpr
      (miss _ hz _ hy ne e out.1 free p).symm⟩)
  have := (card_le_card sub).trans ((card_insert_le ..).trans
    (Nat.add_le_add_right (card_union_le ..) 1))
  omega


/-- Failure against an arbitrary supplied subset controls the whole
incidence with colours of size at most a. -/
theorem debit (cap : Caps c S B b A) (ys : Y ⊆ S) (ap : 0 < a) (price : A ≤ t*a)
    (small : ∀ i ∈ B, mass c S {i} ≤ 2*a)
    (hx : x ∈ S) (bad : ¬ Reach c S Y x a q) :
    (nbr c S B x).card ≤ q+2*q*t+q*a := by
  obtain ⟨E,F,e,f,h⟩ := blocked cap ys ap price bad
  let D := (F ∩ B).biUnion fun i => nbr c S {i} x
  have num : D.card ≤ q*a := (card_biUnion_le_card_mul _ _ a
    fun i hi => degree_bound cap.sym (hx) (small i (mem_inter.mp hi).2)).trans
      (Nat.mul_le_mul_right _ ((card_le_card inter_subset_left).trans f))
  have sub : nbr c S B x ⊆ E ∪ D := by
    intro z hz
    obtain ⟨zs,ne,i⟩ := mem_nbr.mp hz
    by_cases p : z ∈ E
    · exact mem_union_left _ p
    have g : c x z ∈ F := by
      by_contra out
      have k := degree_bound cap.sym zs (small _ i)
      exact (not_lt_of_ge ((card_le_card (filter_subset_filter _ ys)).trans k))
        (h z zs ne p out)
    exact mem_union_right _ (mem_biUnion.mpr ⟨_,mem_inter.mpr ⟨g,i⟩,
      mem_nbr.mpr ⟨zs,ne,mem_singleton_self _⟩⟩)
  exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add e num))

end Rainbow.Directions
