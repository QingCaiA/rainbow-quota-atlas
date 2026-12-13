import Rainbow.Incidence

/-! Bounds for sizes of the colour classes at a vertex outside its list. -/

open Finset
namespace Rainbow.Layer
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S : Finset V} {B : Finset C} {c : V → V → C} {D : V → Finset C}
  {b A q L : ℕ} {w : V}

private lemma join_col (G : Lists c S q D b) (hw : w ∈ S)
    {I : Finset C} {u y : V} (hu : u ∈ S) (hy : y ∈ S)
    (wu : w ≠ u) (wy : w ≠ y) (du : c w u ∉ D w) (dy : c w y ∉ D w)
    (iu : c w u ∈ I) (iy : c w y ∈ I) (ne : c w u ≠ c w y)
    (clean : y ∉ fault c S D w) :
    c u y ∈ I ∪ D w := by
  by_cases a : c w u = c u y
  · exact mem_union_left _ (a ▸ iu)
  by_cases d : c w y = c u y
  · exact mem_union_left _ (d ▸ iy)
  have uy : u ≠ y := fun e => ne (congrArg (c w) e)
  have hit := G.cover w hw u hu y hy ⟨hu,hy,wu,wy,uy,ne,a,d⟩
  exact mem_union_right _ (((hit.resolve_left du).resolve_left dy).resolve_right
    (fun h => clean h.2))

noncomputable def slice (c : V → V → C) (S : Finset V) (D : V → Finset C) (A L : ℕ) (w : V) :=
  S.filter fun u => w ≠ u ∧ c w u ∉ D w ∧ A < L*(nbr c S {c w u} w).card

/-- Unlisted classes of degree greater than A/L have bounded total size. -/
lemma slice_card (H : Caps c S B b A) (G : Lists c S q D b) (hL : b ≤ L) (hw : w ∈ S)
    (lim : ∀ i ∉ D w, (nbr c S {i} w).card ≤ (4*q+8)*b) :
    (slice c S D A L w).card ≤ (8*q+16)*L := by
  let T := slice c S D A L w
  let I := T.image (c w)
  have st : T ⊆ S := filter_subset _ _
  have sizes : I.card*A ≤ L*T.card := by
    calc
      _ = ∑ _i ∈ I, A := by simp
      _ ≤ ∑ i ∈ I, L * (T.filter (fun u => c w u = i)).card := by
        apply sum_le_sum
        intro i hi
        obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
        obtain ⟨_,_,dy,big⟩ := mem_filter.mp hy
        apply big.le.trans
        apply Nat.mul_le_mul_left
        apply card_le_card
        intro u hu
        obtain ⟨a,d,e⟩ := mem_nbr.mp hu
        have f := mem_singleton.mp e
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨a,d,by rwa [f],by rwa [f]⟩,f⟩
      _ ≤ _ := by
        rw [← mul_sum, sum_card_fiberwise_eq_card_filter]
        exact Nat.mul_le_mul_left _ (card_filter_le _ _)
  have row (u : V) (hu : u ∈ T) :
      T.card ≤ (5*q+8)*L + (nbr c T (I ∪ D w) u).card := by
    obtain ⟨us,wu,du,_⟩ := mem_filter.mp hu
    have sub : T ⊆ nbr c S {c w u} w ∪ fault c S D w ∪ nbr c T (I ∪ D w) u := by
      intro y hy
      by_cases clean : y ∈ fault c S D w
      · exact mem_union_left _ (mem_union_right _ clean)
      obtain ⟨ys,wy,dy,_⟩ := mem_filter.mp hy
      by_cases eq : c w u = c w y
      · exact mem_union_left _ (mem_union_left _ (mem_nbr.mpr ⟨ys,wy,mem_singleton.mpr eq.symm⟩))
      exact mem_union_right _ (mem_nbr.mpr ⟨hy,fun e => eq (congrArg (c w) e),
        join_col G hw us ys wu wy du dy (mem_image_of_mem _ hu) (mem_image_of_mem _ hy) eq clean⟩)
    apply (card_le_card sub).trans
    apply (card_union_le _ _).trans
    apply Nat.add_le_add_right
    apply (card_union_le _ _).trans
    have small : (fault c S D w).card ≤ q*b := by have := G.thin w hw; omega
    linarith only [small,lim _ du,Nat.mul_le_mul_left (5*q+8) hL]
  have total := sum_le_sum row
  rw [sum_add_distrib, ← mass_rows] at total
  simp only [sum_const, smul_eq_mul] at total
  have cI := (card_union_le I (D w)).trans (Nat.add_le_add_left (G.size w) _)
  have large := (mass_bound c T (I ∪ D w) A
    (fun i _ => (H.sub st Subset.rfl).all i)).trans (Nat.mul_le_mul_right _ cI)
  have cap : A ≤ L^2 := H.sq.trans (by gcongr)
  change T.card ≤ _
  by_contra! bad
  have tl : L ≤ T.card := by linarith only [bad,Nat.zero_le (q*L),Nat.zero_le L]
  have alt : A ≤ L*T.card := cap.trans (by rw [sq]; exact Nat.mul_le_mul_left L tl)
  have pt : 0 < T.card := H.pos.trans (hL.trans tl)
  linarith only [total,large,sizes,Nat.mul_le_mul_left q alt,
    Nat.mul_lt_mul_of_pos_right bad pt,Nat.zero_le (q*L*T.card),Nat.zero_le (L*T.card)]

end Rainbow.Layer
