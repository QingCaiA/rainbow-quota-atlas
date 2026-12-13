import Rainbow.Params92

/-! One ordered vector chosen before the realization and every allowed deletion. -/

open Finset
namespace Rainbow.Ranks

variable {r x i M R k : ℕ}

lemma cap_room (hx : 1 ≤ x) (space : 2*bulk r x ≤ k) :
    (size r x)^2/k + 1 ≤ ceiling r x := by
  have pos : 0 < bulk r x := by unfold bulk; positivity
  have hk : 0 < k := by omega
  have product : (size r x)^2 = ceiling r x * bulk r x := by
    unfold size ceiling bulk
    rw [← pow_mul,← pow_add]
    congr 1
    omega
  apply Nat.succ_le_of_lt
  rw [Nat.div_lt_iff_lt_mul hk,product]
  exact Nat.mul_lt_mul_of_pos_left (by omega) (by unfold ceiling; positivity)

/-- Even the smallest palette can absorb all charged incidences of U. -/
lemma charge_room (hr : 2 ≤ r) (hm : 1 ≤ M) (hx : 1 ≤ x) (room : 2*R ≤ x) :
    2*(R*size r x) ≤ M*bulk r x*quota r x i := by
  rw [← mul_assoc]
  apply (Nat.mul_le_mul_right _ room).trans
  rw [mul_assoc M]
  apply le_trans _ (Nat.le_mul_of_pos_left _ hm)
  unfold size bulk quota
  rw [← pow_succ',← pow_add]
  apply Nat.pow_le_pow_right hx
  omega

lemma retained_stock {e : Fin k → ℕ} {c : Fin (size r x) → Fin (size r x) → Fin k}
    (hr : 2 ≤ r) (hm : 1 ≤ M) (hx : 1 ≤ x) (room : 2*R ≤ x)
    (cap : ∀ j, e j ≤ ceiling r x)
    (bands : ∀ i < r+1, ∃ B : Finset (Fin k), B.card = M*bulk r x ∧ ∀ j ∈ B, e j = quota r x i)
    (sym : ∀ u v, c u v = c v u) (eq : ∀ j, mass c univ {j} = 2*e j)
    (U : Finset (Fin (size r x))) (few : U.card ≤ R) : Stock c (univ \ U) r x M := by
  let S := univ \ U
  have sub : S ⊆ univ := sdiff_subset
  have n : (univ : Finset (Fin (size r x))).card = size r x := by simp
  have down (B : Finset (Fin k)) := mass_mono (c:=c) (F:=B) sub Subset.rfl
  refine ⟨sym,(card_le_card sub).trans n.le,?_,?_⟩
  · intro j
    exact (down {j}).trans ((eq j).le.trans (Nat.mul_le_mul_left 2 (cap j)))
  intro i hi
  obtain ⟨B,bc,weights⟩ := bands i (by omega)
  have full : mass c univ B = 2*(M*bulk r x*quota r x i) := by
    rw [mass_sum,← bc,← sum_const_nat weights,mul_sum]
    exact sum_congr rfl fun j _ => eq j
  refine ⟨B,fun j hj => (down {j}).trans (by rw [eq,weights _ hj]),?_,(down B).trans full.le⟩
  have loss := mass_drop sym B sub
  rw [show univ \ S = U from Finset.sdiff_sdiff_eq_self (subset_univ _),full] at loss
  have rows := sum_le_sum (s:=U) fun u _ =>
    show (nbr c univ B u).card ≤ size r x from (card_filter_le ..).trans n.le
  rw [sum_const,smul_eq_mul] at rows
  have pay := (Nat.mul_le_mul_left 2 (rows.trans (Nat.mul_le_mul_right _ few))).trans
    (charge_room (i:=i) hr hm hx room)
  change _ ≤ mass c S B
  omega

lemma stock_vector (hr : 2 ≤ r) (hm : 1 ≤ M) (hx : 1 ≤ x) (room : 2*R ≤ x)
    (space : (2*(r+1)*M+2)*bulk r x ≤ k) (hk : 2*k ≤ size r x) :
    ∃ e : Fin k → ℕ, (∑ i, e i) = (size r x).choose 2 ∧
      (∃ c : Fin (size r x) → Fin (size r x) → Fin k, (∀ u v, c u v = c v u) ∧
        ∀ i, mass c univ {i} = 2*e i) ∧
      ∀ c : Fin (size r x) → Fin (size r x) → Fin k, (∀ u v, c u v = c v u) →
        (∀ i, mass c univ {i} = 2*e i) →
        ∀ U : Finset (Fin (size r x)), U.card ≤ R → Stock c (univ \ U) r x M := by
  have pos : 0 < bulk r x := by unfold bulk; positivity
  rw [add_mul] at space
  have kp : 1 ≤ k := by omega
  have many : 2*((r+1)*(M*bulk r x)) ≤ k := by
    rw [← mul_assoc,← mul_assoc]
    omega
  have valid (i : ℕ) (hi : i < r+1) : quota r x i ≤ bulk r x :=
    Nat.pow_le_pow_right hx (by omega)
  obtain ⟨e,sum,cap,bands⟩ := allocate k (size r x) (M*bulk r x) (bulk r x) (r+1)
    (quota r x) kp hk (by omega) many valid
  have ceiling_bound := cap_room (r:=r) (k:=k) hx (by omega)
  exact ⟨e,sum,any_budget kp e sum,fun _ sym eq =>
    retained_stock hr hm hx room (fun j => (cap j).trans ceiling_bound) bands sym eq⟩

end Rainbow.Ranks
