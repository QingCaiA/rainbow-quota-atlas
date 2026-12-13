import Rainbow.Frequency
import Rainbow.SmallRow

/-! Local list frequencies and global exceptions for larger windmills. -/
open Finset
namespace Rainbow
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T R U : Finset V} {B I : Finset C} {b A q m : ℕ}
  {c : V → V → C} {D : V → Finset C} {v u : V} {r : C}

namespace Petals
lemma mentions_total (G : Lists c S q D b) (T : Finset V) (I : Finset C) :
    (∑ i ∈ I, (mentions D T i).card) ≤ T.card*q := by
  calc
    _ = ∑ y ∈ T, (I.filter fun i => i ∈ D y).card := by
      simp only [mentions, card_eq_sum_ones, sum_filter]
      rw [sum_comm]
    _ ≤ ∑ _y ∈ T, q := by
      apply sum_le_sum
      intro y _
      exact (card_le_card (show I.filter (fun i => i ∈ D y) ⊆ D y from
        fun _ hi => (mem_filter.mp hi).2)).trans (G.size y)
    _ = _ := by simp

noncomputable def frequent (D : V → Finset C) (T : Finset V) (m : ℕ) :=
  (T.biUnion D).filter fun i => T.card < m * (mentions D T i).card

omit [DecidableEq V] in
lemma rare {i : C} (h : i ∉ frequent D T m) :
    m * (mentions D T i).card ≤ T.card := by
  by_contra! he
  apply h
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (mentions D T i).card by
    by_contra! e
    rw [Nat.eq_zero_of_le_zero e, mul_zero] at he
    omega)
  exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨y,(mem_filter.mp hy).1,(mem_filter.mp hy).2⟩,he⟩

lemma frequent_card (G : Lists c S q D b) (T : Finset V) (ht : 0 < T.card) :
    (frequent D T m).card ≤ (m*q) := by
  let I := frequent D T m
  have a : I.card*T.card ≤ T.card*(m*q) := by
    calc
      _ = ∑ _i ∈ I, T.card := by simp
      _ ≤ ∑ i ∈ I, m*(mentions D T i).card :=
        sum_le_sum (fun _ hi => le_of_lt (mem_filter.mp hi).2)
      _ ≤ m*(T.card*q) := by rw [← mul_sum]; exact Nat.mul_le_mul_left _ (mentions_total G T I)
      _ = _ := by ring
  rw [mul_comm T.card] at a
  exact Nat.le_of_mul_le_mul_right a ht

lemma rare_union (G : Lists c S q D b) (T : Finset V) (u : V) :
    m * ((D u \ frequent D T m).biUnion (mentions D T)).card ≤ q*T.card := by
  let I := D u \ frequent D T m
  calc
    _ ≤ m * (∑ i ∈ I, (mentions D T i).card) := Nat.mul_le_mul_left _ card_biUnion_le
    _ = ∑ i ∈ I, m * (mentions D T i).card := mul_sum ..
    _ ≤ ∑ _i ∈ I, T.card := sum_le_sum fun i hi => rare (mem_sdiff.mp hi).2
    _ = I.card*T.card := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ ((card_le_card sdiff_subset).trans (G.size u))

end Petals
end Rainbow
