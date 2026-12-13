import Rainbow.Return
import Rainbow.ListBound

/-!
# Rainbow paths with both endpoints prescribed

A small-colour neighbour of the terminal vertex is useful if it can
always complete a path in two steps. The exceptions have short lists
which cover both ends of almost every pair. Peeling the useful vertices
then gives room for a path of the desired length.
-/

open Finset
namespace Rainbow
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T Y U : Finset V} {c : V → V → C} {B : Finset C} {b A h : ℕ} {v w : V}

noncomputable def bridgeRate (h : ℕ) : ℕ := 5*h*h + 6*h + 12

/-- Robust two-step completion through a specified set of intermediate vertices. -/
def FinishAt (c : V → V → C) (T : Finset V) (w : V) (h : ℕ) (y : V) : Prop :=
  ∀ (U : Finset V) (F : Finset C), U.card ≤ h → F.card ≤ h →
    ∃ x ∈ T, x ∉ U ∧ c y x ∉ F ∧ c w x ∉ F ∧ c y x ≠ c w x

private lemma bridge_list (H : Caps c S B b A) (hw : w ∈ S) (F : Finset C)
    (few : F.card ≤ h) : (nbr c S (B ∩ F) w).card ≤ h*b := by
  let g := fun i => nbr c S {i} w
  have sub : nbr c S (B ∩ F) w ⊆ (B ∩ F).biUnion g := by
    intro x hx
    obtain ⟨hs,ne,hi⟩ := mem_nbr.mp hx
    exact mem_biUnion.mpr ⟨_,hi,mem_nbr.mpr ⟨hs,ne,mem_singleton_self _⟩⟩
  apply (card_le_card sub).trans
  exact (card_biUnion_le_card_mul _ g _ (fun i hi =>
    degree_bound H.sym hw (H.small i (mem_inter.mp hi).1))).trans
    (Nat.mul_le_mul_right _ ((card_le_card inter_subset_right).trans few))

lemma bridge_bad (H : Caps c S B b A) (hw : w ∈ S)
    (sub : Y ⊆ nbr c S B w)
    (bad : ∀ y ∈ Y, ¬ FinishAt c (nbr c S B w) w h y) :
    Y.card ≤ 1 + 2*(h + h*b + b) + 2*h*b := by
  have block (y : V) : ∃ (U : Finset V) (F : Finset C),
      U.card ≤ h ∧ F.card ≤ h ∧ (y ∈ Y → ∀ x ∈ nbr c S B w, x ∉ U →
        c w x ∉ F → c y x ≠ c w x → c y x ∈ F) := by
    by_cases hy : y ∈ Y
    · have nope := bad y hy
      unfold FinishAt at nope
      push_neg at nope
      obtain ⟨U,F,hu,hf,fail⟩ := nope
      refine ⟨U,F,hu,hf,fun _ x hx out free ne => ?_⟩
      by_contra unused
      exact ne (fail x hx out unused free)
    · exact ⟨∅,∅,by simp,by simp,fun e => (hy e).elim⟩
  choose U F hit using block
  let E := fun y => U y ∪ nbr c S (B ∩ F y) w ∪ nbr c S {c w y} y
  have incl : Y ⊆ S := fun _ hy => (mem_nbr.mp (sub hy)).1
  refine sparse_lists H incl F E (fun y _ => (hit y).2.1) ?_ ?_
  · intro y hy
    exact (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
      (Nat.add_le_add (hit y).1 (bridge_list H hw _ (hit y).2.1)))
      (degree_bound H.sym (incl hy) (H.small _ (mem_nbr.mp (sub hy)).2.2)))
  · intro y hy z hz ne yz zy
    obtain ⟨zs,wz,col⟩ := mem_nbr.mp (sub hz)
    apply (hit y).2.2 hy z (sub hz)
    · exact fun e => yz (mem_union_left _ (mem_union_left _ e))
    · exact fun e => yz (mem_union_left _ (mem_union_right _
        (mem_nbr.mpr ⟨zs,wz,mem_inter.mpr ⟨col,e⟩⟩)))
    · exact fun e => zy (mem_union_right _ (mem_nbr.mpr
        ⟨incl hy,ne.symm,mem_singleton.mpr ((H.sym z y).trans e)⟩))

end Rainbow
