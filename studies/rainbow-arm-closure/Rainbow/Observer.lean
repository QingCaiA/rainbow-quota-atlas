import Rainbow.Incidence

/-!
# Doubly listed edges seen from an observer

At u restrict to nonexceptional vertices w whose spoke has a large colour
listed at w and absent from the list at u. An internal edge which is small or listed
at both endpoints either has its colour in the list at u, or a spoke
colour on the opposite endpoint's list.
The first cost is bounded for each observer. The second is summed over all
observers before using the bound on their multiplicities.
-/
open Finset
namespace Rainbow.Layer

variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {c : V → V → C} {D : V → Finset C} {S T : Finset V} {B : Finset C}
  {z m : V → ℕ} {b A K Z q : ℕ}

noncomputable def W (c : V → V → C) (S : Finset V) (D : V → Finset C) (u : V) :=
  S.filter fun w => w ≠ u ∧ c w u ∈ D w ∧ c w u ∉ D u

/-- The inner estimate uses only witnesses outside the exceptional set at u. -/
noncomputable def visible (c : V → V → C) (S : Finset V) (B : Finset C)
    (D : V → Finset C) (u : V) :=
  (W c S D u \ nbr c S B u) \ fault c S D u

lemma visible_sub (c : V → V → C) (S : Finset V) (B : Finset C)
    (D : V → Finset C) (u : V) : visible c S B D u ⊆ S :=
  sdiff_subset.trans (sdiff_subset.trans (filter_subset _ _))

noncomputable def bad (c : V → V → C) (D : V → Finset C) (z : V → ℕ) (T : Finset V) :=
  ∑ w ∈ T, ∑ v ∈ T,
    if w = v ∨ (c w v ∈ D w ∧ c w v ∈ D v) then z w*z v else 0

private noncomputable def observerIncidences (c : V → V → C) (S : Finset V)
    (D : V → Finset C) (z : V → ℕ) (u : V) :=
  ∑ w ∈ S, z w * (nbr c S (D w) u).card

private lemma load_total (H : Caps c S B b A) (G : Lists c S q D b)
    (sz : (∑ w ∈ S, z w) = Z) :
    (∑ u ∈ S, observerIncidences c S D z u) ≤ Z * (q * (2*A)) := by
  unfold observerIncidences
  rw [sum_comm, ← sz, sum_mul]
  apply sum_le_sum
  intro w _
  rw [← mul_sum, ← mass_rows]
  exact Nat.mul_le_mul_left _ ((mass_bound c S (D w) A (fun i _ => H.all i)).trans
    (Nat.mul_le_mul_right _ (G.size w)))

private lemma one_observer (H : Caps c S B b A) (G : Lists c S q D b)
    (hz : ∀ w ∈ S, z w ≤ K*b) (sz : (∑ w ∈ S, z w) = Z) (u : V) (hu : u ∈ S) :
    bad c (fun w => D w ∪ B) z (visible c S B D u) ≤
      K*b*Z + (K*b)^2 * (q*(2*A)) + 2*(K*b)*observerIncidences c S D z u := by
  let T := visible c S B D u
  have sub : T ⊆ S := visible_sub c S B D u
  let diag := fun w v : V => if w = v then K*b*z w else 0
  let edge := fun w v : V => if v ∈ nbr c T (D u) w then (K*b)^2 else 0
  let hit := fun w v : V => if v ∈ nbr c T (D w) u then K*b*z w else 0
  have hd : (∑ w ∈ T, ∑ v ∈ T, diag w v) ≤ K*b*Z := by
    apply le_trans _ (Nat.mul_le_mul_left (K*b) ((sum_le_sum_of_subset sub).trans sz.le))
    rw [mul_sum]
    exact sum_le_sum fun w hw => by simp [diag,hw]
  have he : (∑ w ∈ T, ∑ v ∈ T, edge w v) ≤ (K*b)^2 * (q*(2*A)) := by
    have d := (mass_bound c T (D u) A (fun i _ => (H.sub sub Subset.rfl).all i)).trans
      (Nat.mul_le_mul_right _ (G.size u))
    apply le_trans _ (Nat.mul_le_mul_left _ d)
    rw [mass_rows, mul_sum]
    apply sum_le_sum
    intro w _
    have a : T.filter (fun v => v ∈ nbr c T (D u) w) = nbr c T (D u) w :=
      filter_mem_eq_inter.trans (inter_eq_right.mpr (filter_subset _ _))
    simp only [edge, ← sum_filter, a, sum_const, smul_eq_mul, mul_comm, le_refl]
  have hi : (∑ w ∈ T, ∑ v ∈ T, hit w v) ≤ K*b * observerIncidences c S D z u := by
    unfold observerIncidences
    rw [mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset sub)
    apply sum_le_sum
    intro w _
    have a : T.filter (fun v => v ∈ nbr c T (D w) u) = nbr c T (D w) u :=
      filter_mem_eq_inter.trans (inter_eq_right.mpr (filter_subset _ _))
    simp only [hit, ← sum_filter, a, sum_const, smul_eq_mul]
    rw [mul_comm, ← mul_assoc]
    exact Nat.mul_le_mul_left _ (card_le_card (filter_subset_filter _ sub))
  have hflip : (∑ w ∈ T, ∑ v ∈ T, hit v w) ≤ K*b * observerIncidences c S D z u := by
    rw [sum_comm]
    exact hi
  calc
    _ ≤ ∑ w ∈ T, ∑ v ∈ T, (diag w v + edge w v + hit w v + hit v w) := by
      apply sum_le_sum
      intro w hw
      apply sum_le_sum
      intro v hv
      obtain ⟨w₀,clean⟩ := mem_sdiff.mp hw
      have v₀ := (mem_sdiff.mp hv).1
      obtain ⟨ws,wu,iw,nw⟩ := mem_filter.mp (mem_sdiff.mp w₀).1
      obtain ⟨vs,vu,iv,nv⟩ := mem_filter.mp (mem_sdiff.mp v₀).1
      have wr : c w u ∉ B := fun h => (mem_sdiff.mp w₀).2
        (mem_nbr.mpr ⟨ws,wu.symm,(H.sym u w).symm ▸ h⟩)
      have vr : c v u ∉ B := fun h => (mem_sdiff.mp v₀).2
        (mem_nbr.mpr ⟨vs,vu.symm,(H.sym u v).symm ▸ h⟩)
      split
      next h =>
        by_cases e : w = v
        · have le : z w*z v ≤ diag w v := by
            simp only [diag, if_pos e]
            rw [mul_comm]
            exact Nat.mul_le_mul_right _ (hz v vs)
          omega
        obtain ⟨a,d⟩ := h.resolve_left e
        by_cases f : c w v ∈ D u
        · have le : z w*z v ≤ edge w v := by
            rw [show edge w v = (K*b)^2 from if_pos (mem_nbr.mpr ⟨hv,e,f⟩), sq]
            exact Nat.mul_le_mul (hz w ws) (hz v vs)
          omega
        by_cases g : c v u ∈ D w
        · have le : z w*z v ≤ hit w v := by
            have t : v ∈ nbr c T (D w) u := mem_nbr.mpr ⟨hv,vu.symm,(H.sym u v).symm ▸ g⟩
            simp only [hit,if_pos t]
            rw [mul_comm]
            exact Nat.mul_le_mul_right _ (hz v vs)
          omega
        by_cases k : c w u ∈ D v
        · have le : z w*z v ≤ hit v w := by
            have t : w ∈ nbr c T (D v) u := mem_nbr.mpr ⟨hw,wu.symm,(H.sym u w).symm ▸ k⟩
            simp only [hit,if_pos t]
            exact Nat.mul_le_mul_right _ (hz w ws)
          omega
        have l := G.cover u hu w ws v vs
          ⟨ws,vs,wu.symm,vu.symm,e,
            by rw [H.sym u w,H.sym u v]; exact fun eq => g (eq ▸ iw),
            by rw [H.sym u w]; exact fun eq => k ((mem_union.mp (eq.symm ▸ d)).resolve_right wr),
            by rw [H.sym u v]; exact fun eq => g ((mem_union.mp (eq.symm ▸ a)).resolve_right vr)⟩
        rw [H.sym u w,H.sym u v] at l
        exact False.elim (clean ((((l.resolve_left nw).resolve_left nv).resolve_left f).1))
      next => exact Nat.zero_le _
    _ ≤ _ := by
      simp only [sum_add_distrib]
      linarith only [hd,he,hi,hflip]

/-- Average bound for the internal weight of small or doubly listed
edges, including the diagonal, seen by observers with multiplicity m. -/
theorem observer_bound (H : Caps c S B b A) (G : Lists c S q D b)
    (hz : ∀ w ∈ S, z w ≤ K*b) (hm : ∀ u ∈ S, m u*b ≤ K*A)
    (sz : (∑ w ∈ S, z w) = Z) (sm : (∑ u ∈ S, m u) = Z)
    (big : b^2 ≤ Z) (ha : b ≤ A) :
    (∑ u ∈ S, m u * bad c (fun w => D w ∪ B) z (visible c S B D u)) ≤
      (K + 6*q*K^2)*A*Z*Z := by
  let P := K*b*Z + (K*b)^2 * (q*(2*A))
  calc
    _ ≤ ∑ u ∈ S, (m u * P + (2*K*(K*A)) * observerIncidences c S D z u) := by
      apply sum_le_sum
      intro u hu
      apply le_trans (Nat.mul_le_mul_left _ (one_observer H G hz sz u hu))
      unfold P
      linarith only [Nat.mul_le_mul_right (2*K*observerIncidences c S D z u) (hm u hu)]
    _ ≤ Z * P + (2*K*(K*A)) * (Z * (q*(2*A))) := by
      rw [sum_add_distrib, ← sum_mul, sm, ← mul_sum]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (load_total H G sz)) _
    _ ≤ _ := by
      unfold P
      have az := H.sq.trans big
      linarith only [Nat.mul_le_mul_left (K*Z*Z) ha,
        Nat.mul_le_mul_left (2*K^2*q*A*Z) big, Nat.mul_le_mul_left (4*K^2*q*A*Z) az]

end Rainbow.Layer
