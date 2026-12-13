import Rainbow.Observer

/-!
# Weighted counts for list incidences

An ordered pair is charged either to a colour listed at both endpoints or
to one of its endpoints where the colour is absent. The former charge
admits two bounds for a fixed colour, using its total list weight and
its edge budget. The latter is handled by a row estimate.
-/

open Finset
namespace Rainbow.Layer
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {c : V → V → C} {D : V → Finset C} {S T : Finset V} {B : Finset C}
  {z f : V → ℕ} {b A K Z q M : ℕ}

private lemma single_colour (H : Caps c S B b A) (hz : ∀ w ∈ S, z w ≤ K*b)
    (ht : T ⊆ S) (i : C) :
    (∑ p ∈ pairs c T {i}, z p.1*z p.2) ≤
      (1 + 2*K^2)*b^2*(∑ w ∈ T, z w) := by
  let t := ∑ w ∈ T, z w
  change _ ≤ (1 + 2*K^2)*b^2*t
  rcases le_total t (b^2) with h|h
  · calc
      _ ≤ ∑ p ∈ T ×ˢ T, z p.1*z p.2 := sum_le_sum_of_subset (filter_subset _ _)
      _ = t*t := by rw [sum_product]; exact (sum_mul_sum T T z z).symm
      _ ≤ _ := Nat.mul_le_mul_right _ (h.trans (Nat.le_mul_of_pos_left _ (by omega)))
  · calc
      _ ≤ ∑ _p ∈ pairs c T {i}, (K*b)*(K*b) := by
        apply sum_le_sum
        rintro ⟨w,v⟩ hp
        obtain ⟨hw,hv,_⟩ := mem_pairs.mp hp
        exact Nat.mul_le_mul (hz w (ht hw)) (hz v (ht hv))
      _ = mass c T {i} * ((K*b)*(K*b)) := by simp [mass]
      _ ≤ (2*t) * ((K*b)*(K*b)) := by
        exact Nat.mul_le_mul_right _ (((H.sub ht Subset.rfl).all i).trans
          (Nat.mul_le_mul_left _ (H.sq.trans h)))
      _ ≤ _ := by linarith only [Nat.zero_le (b^2*t)]

/-- Global weighted cost of the diagonal and the edges listed at both ends. -/
theorem bad_total (H : Caps c S B b A) (G : Lists c S q D b)
    (hz : ∀ w ∈ S, z w ≤ K*b) (sz : (∑ w ∈ S, z w) = Z) :
    bad c D z S ≤ (K + q*(1 + 2*K^2))*b^2*Z := by
  let I := S.biUnion D
  let E := (S ×ˢ S).filter fun p => p.1 ≠ p.2 ∧ c p.1 p.2 ∈ D p.1 ∧ c p.1 p.2 ∈ D p.2
  let g := fun p : V × V => c p.1 p.2
  let t := fun p : V × V => z p.1*z p.2
  have hI : (∑ i ∈ I, ∑ w ∈ mentions D S i, z w) ≤ q*Z := by
    simp only [mentions, sum_filter]
    rw [sum_comm, ← sz, mul_sum]
    apply sum_le_sum
    intro w _
    have h : (I.filter fun i => i ∈ D w) ⊆ D w := fun _ hi => (mem_filter.mp hi).2
    rw [← sum_filter, sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((card_le_card h).trans (G.size w))
  have colors : ∀ p ∈ E, g p ∈ I := by
    rintro ⟨w,v⟩ hp
    obtain ⟨ws,_,a,_⟩ := mem_filter.mp hp
    exact mem_biUnion.mpr ⟨w,(mem_product.mp ws).1,a⟩
  have cost : (∑ p ∈ E, t p) ≤ (1 + 2*K^2)*b^2*(q*Z) := by
    apply le_trans _ (Nat.mul_le_mul_left _ hI)
    rw [← sum_fiberwise_of_maps_to colors t, mul_sum]
    apply sum_le_sum
    intro i _
    have sub : E.filter (fun p => g p = i) ⊆ pairs c (mentions D S i) {i} := by
      rintro ⟨w,v⟩ hp
      obtain ⟨he,rfl⟩ := mem_filter.mp hp
      obtain ⟨ws,ne,a,j⟩ := mem_filter.mp he
      obtain ⟨sw,sv⟩ := mem_product.mp ws
      exact mem_pairs.mpr ⟨mem_filter.mpr ⟨sw,a⟩,mem_filter.mpr ⟨sv,j⟩,ne,mem_singleton_self _⟩
    exact (sum_le_sum_of_subset sub).trans (single_colour H hz (filter_subset _ _) i)
  calc
    _ ≤ (∑ w ∈ S, K*b*z w) + ∑ p ∈ E, t p := by
      simp only [E, t, sum_filter, sum_product, bad, ← sum_add_distrib]
      apply sum_le_sum
      intro w hw
      rw [show K*b*z w = ∑ v ∈ S, if w = v then K*b*z w else 0 by simp [hw],
        ← sum_add_distrib]
      apply sum_le_sum
      intro v _
      by_cases eq : w = v
      · subst v
        simpa only [if_pos,or_true,true_or,ne_eq,not_true_eq_false,false_and,
          if_false,add_zero] using Nat.mul_le_mul_right (z w) (hz w hw)
      · simp [eq]
    _ ≤ _ := by
      rw [← mul_sum, sz]
      have bs : b ≤ b^2 := by simpa only [sq] using Nat.le_mul_of_pos_left b H.pos
      linarith only [cost,Nat.mul_le_mul_left (K*Z) bs]

noncomputable def spill (c : V → V → C) (S : Finset V) (D : V → Finset C)
    (b : ℕ) (u : V) :=
  S.filter fun w => w ≠ u ∧ c w u ∈ D u ∧ b < (nbr c S {c w u} w).card

/-- The large classes at w whose colour is on u's list charge disjoint rows. -/
theorem spill_bound (H : Caps c S B b A) (G : Lists c S q D b)
    (hz : ∀ w ∈ S, z w ≤ K*b) (u : V) :
    (∑ w ∈ spill c S D b u, z w) ≤ 2*q*K*A := by
  calc
    _ ≤ ∑ w ∈ spill c S D b u, K*(nbr c S (D u) w).card := by
      apply sum_le_sum
      intro w hw
      obtain ⟨ws,_,du,large⟩ := mem_filter.mp hw
      refine (hz w ws).trans (Nat.mul_le_mul_left _ (large.le.trans (card_le_card ?_)))
      intro y hy
      obtain ⟨ys,wy,col⟩ := mem_nbr.mp hy
      exact mem_nbr.mpr ⟨ys,wy,(mem_singleton.mp col).symm ▸ du⟩
    _ ≤ K*mass c S (D u) := by
      rw [← mul_sum]
      exact Nat.mul_le_mul_left _ (row_sum_le Subset.rfl (filter_subset _ _) c _)
    _ ≤ K*(q*(2*A)) := Nat.mul_le_mul_left _
      ((mass_bound c S (D u) A (fun i _ => H.all i)).trans (Nat.mul_le_mul_right _ (G.size u)))
    _ = _ := by ring

/-- Convert a row estimate for unlisted colours to a quadratic inequality. -/
theorem energy (H : Caps c S B b A)
    (row : ∀ w ∈ T, (∑ v ∈ T.filter (fun v => w ≠ v ∧ c w v ∉ D w), z v) ≤ M + f w) :
    (∑ w ∈ T, z w)^2 ≤ bad c D z T + 2*(M*(∑ w ∈ T, z w) + ∑ w ∈ T, z w*f w) := by
  let e := fun w v : V => if w ≠ v ∧ c w v ∉ D w then z w*z v else 0
  have direct : (∑ w ∈ T, ∑ v ∈ T, e w v) ≤ M*(∑ w ∈ T, z w) + ∑ w ∈ T, z w*f w := by
    rw [mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro w hw
    rw [mul_comm M, ← mul_add]
    apply le_trans _ (Nat.mul_le_mul_left _ (row w hw))
    rw [mul_sum, sum_filter]
  have swap : (∑ w ∈ T, ∑ v ∈ T, e v w) ≤ M*(∑ w ∈ T, z w) + ∑ w ∈ T, z w*f w := by
    rw [sum_comm]
    exact direct
  rw [sq, sum_mul_sum, two_mul]
  apply le_trans _ (Nat.add_le_add_left (Nat.add_le_add direct swap) _)
  simp only [bad, ← sum_add_distrib]
  apply sum_le_sum
  intro w _
  apply sum_le_sum
  intro v _
  by_cases eq : w = v
  · simp [eq,e]
  by_cases a : c w v ∈ D w
  · by_cases d : c w v ∈ D v
    · simp [eq,a,d]
    · simp [e,eq,Ne.symm eq,H.sym v w,a,d,mul_comm]
  · simp [e,eq,a]

end Rainbow.Layer
