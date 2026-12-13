import Rainbow.Loads
import Rainbow.Energy

/-!
# From the rows of all bands to one quadratic estimate

The rows can be charged across different bands. Disjointness lets us sum
the charges before counting, so that every target is paid for with its
actual multiplicity. Only the constant part of the row bound is paid
once for every band. Small spokes are counted separately, just once
for the whole graph, since their colour can coincide with a target edge.
-/

open Finset
namespace Rainbow.Layer
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {c : V → V → C} {D : V → Finset C} {S : Finset V} {B : Finset C}
  {z : V → ℕ} {b A q Z M : ℕ} {J : Finset ℕ} {X : ℕ → Finset V} {U : V → Finset V}

private lemma band_charge (disj : ∀ f : V → ℕ, (∑ L ∈ J, ∑ v ∈ X L, f v) ≤ ∑ v ∈ S, f v)
    (P U : V → Finset V) (w : V) :
    (∑ L ∈ J, charge S (X L) U P w) ≤ charge S S U P w := by
  unfold charge
  rw [sum_comm]
  apply sum_le_sum
  intro u _
  by_cases hw : w ∈ P u
  · simpa only [if_pos hw, load, card_eq_sum_ones, sum_filter] using
      disj (fun v => if u ∈ U v then 1 else 0)
  · simp [hw]

theorem cross_square (F : Links c S B D b A q U z)
    (cover : ∀ f : V → ℕ, (∀ v ∈ S, height c S D v < 100*q^2*b → f v = 0) →
      (∑ L ∈ J, ∑ v ∈ X L, f v) = ∑ v ∈ S, f v)
    (disj : ∀ f : V → ℕ, (∑ L ∈ J, ∑ v ∈ X L, f v) ≤ ∑ v ∈ S, f v)
    (row : ∀ L ∈ J, ∀ w ∈ S,
      (∑ v ∈ (X L).filter (fun v => w ≠ v ∧ c w v ∉ D w ∪ B), z v) ≤
        M*A + charge S (X L) U (fun u => spill c S D b u ∪ (W c S D u \ nbr c S B u)) w)
    (sz : (∑ w ∈ S, z w) = Z) :
    Z^2 ≤ ((2*q) + q*(1 + 2*(2*q)^2) + 2*(2*q)*(2*q) + 2*q*(2*q))*b^2*Z +
      (2*(J.card*M+2*q*(2*q)))*A*Z +
      2*∑ u ∈ S, load S U u*(∑ w ∈ visible c S B D u, z w) := by
  let P := fun u => spill c S D b u ∪ (W c S D u \ nbr c S B u)
  have hz (v : V) (hv : v ∈ S) := F.size hv
  have outside (w : V) (hw : w ∈ S) :
      (∑ v ∈ S.filter (fun v => w ≠ v ∧ c w v ∉ D w ∪ B), z v) ≤
        J.card*(M*A) + charge S S U P w := by
    let g := fun v => if w ≠ v ∧ c w v ∉ D w ∪ B then z v else 0
    have low (v : V) (hv : v ∈ S) (he : height c S D v < 100*q^2*b) : g v = 0 := by
      simp [g,F.weight v,F.high v hv he]
    have bound := sum_le_sum (s := J) (fun L hL => row L hL w hw)
    rw [sum_add_distrib,sum_const,smul_eq_mul] at bound
    simp only [sum_filter] at bound ⊢
    rw [← cover g low]
    exact bound.trans (Nat.add_le_add_left (band_charge disj P U w) _)
  have full (w : V) (hw : w ∈ S) :
      (∑ v ∈ S.filter (fun v => w ≠ v ∧ c w v ∉ D w), z v) ≤
        (2*q*b*(2*q*b) + J.card*(M*A)) + charge S S U P w := by
    let T := S.filter (fun v => w ≠ v ∧ c w v ∉ D w ∪ B)
    have sub : S.filter (fun v => w ≠ v ∧ c w v ∉ D w) ⊆ nbr c S B w ∪ T := by
      intro v hv
      obtain ⟨vs,wv,h⟩ := mem_filter.mp hv
      by_cases e : c w v ∈ B
      · exact mem_union_left _ (mem_nbr.mpr ⟨vs,wv,e⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨vs,wv,fun i => e ((mem_union.mp i).resolve_left h)⟩)
    have small : (∑ v ∈ nbr c S B w, z v) ≤ 2*q*b*(2*q*b) := by
      calc
        _ ≤ ∑ _v ∈ nbr c S B w, 2*q*b :=
          sum_le_sum fun v hv => hz v (mem_nbr.mp hv).1
        _ = (nbr c S B w).card*(2*q*b) := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ (listed_row F.caps F.lists F.large hw)
    have un : (∑ v ∈ nbr c S B w ∪ T, z v) ≤
        (∑ v ∈ nbr c S B w, z v) + ∑ v ∈ T, z v :=
      (Nat.le_add_right _ _).trans_eq sum_union_inter
    rw [add_assoc]
    exact (sum_le_sum_of_subset sub).trans (un.trans (Nat.add_le_add small (outside w hw)))
  -- The band bound may still charge exceptional witnesses. Remove them
  -- before applying the observer estimate, once over all bands.
  have clean (u : V) (hu : u ∈ S) :
      (∑ w ∈ W c S D u \ nbr c S B u, z w) ≤
        q*b*(2*q*b) + ∑ w ∈ visible c S B D u, z w := by
    let E := S ∩ fault c S D u
    have few : E.card ≤ q*b := by
      apply (card_le_card inter_subset_right).trans
      have := F.lists.thin u hu
      omega
    have cost : (∑ w ∈ E, z w) ≤ q*b*(2*q*b) := by
      apply le_trans _ (Nat.mul_le_mul_right _ few)
      rw [← smul_eq_mul,← sum_const]
      exact sum_le_sum fun w hw => hz w (mem_inter.mp hw).1
    have sub : W c S D u \ nbr c S B u ⊆ E ∪ visible c S B D u := by
      intro w hw
      by_cases h : w ∈ fault c S D u
      · exact mem_union_left _ (mem_inter.mpr ⟨(mem_filter.mp (mem_sdiff.mp hw).1).1,h⟩)
      exact mem_union_right _ (mem_sdiff.mpr ⟨hw,h⟩)
    apply (sum_le_sum_of_subset sub).trans
    apply le_trans _ (Nat.add_le_add_right cost _)
    exact (Nat.le_add_right _ _).trans_eq sum_union_inter
  have chargeCost :
      (∑ w ∈ S, z w * charge S S U P w) ≤
        Z*(2*q*(2*q)*A + q*b*(2*q*b)) + ∑ u ∈ S, load S U u*(∑ w ∈ visible c S B D u, z w) := by
    rw [charge_flip]
    calc
      _ ≤ ∑ u ∈ S, (load S U u*(2*q*(2*q)*A + q*b*(2*q*b)) +
            load S U u*(∑ w ∈ visible c S B D u, z w)) := by
        apply sum_le_sum
        intro u hu
        rw [← mul_add,add_assoc (2*q*(2*q)*A)]
        apply Nat.mul_le_mul_left
        have un : (∑ w ∈ P u, z w) ≤
            (∑ w ∈ spill c S D b u, z w) + ∑ w ∈ W c S D u \ nbr c S B u, z w := by
          exact (Nat.le_add_right _ _).trans_eq sum_union_inter
        apply le_trans (sum_le_sum_of_subset inter_subset_right)
        exact un.trans (Nat.add_le_add (spill_bound F.caps F.lists hz u) (clean u hu))
      _ = _ := by rw [sum_add_distrib,← sum_mul,F.total Subset.rfl,sz]
  have count := energy F.caps full
  rw [sz] at count
  linarith only [count, bad_total F.caps F.lists hz sz, chargeCost]

end Rainbow.Layer
