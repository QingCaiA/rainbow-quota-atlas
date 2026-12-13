import Rainbow.Loads
import Rainbow.Energy

/-! Restrict the energy inequality to a set of vertices and use the
doubling partition of the sources only once. -/

open Finset
namespace Rainbow.Layer

variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T Y : Finset V} {B : Finset C} {b A q M : ℕ}
  {c : V → V → C} {D : V → Finset C} {U : V → Finset V} {z : V → ℕ}
  {J : Finset ℕ} {X : ℕ → Finset V}

private lemma part_square (F : Links c S B D b A q U z) (hy : Y ⊆ S)
    (row : ∀ w ∈ Y, (∑ v ∈ Y.filter (fun v => w ≠ v ∧ c w v ∉ D w ∪ B), z v) ≤
      M*A + charge S Y U (spill c S D b) w) (T : Finset V) :
    (∑ v ∈ Y ∩ T, z v)^2 ≤ bad c (fun w => D w ∪ B) z (Y ∩ T) +
      (2*(M+2*q*(2*q)))*A*(∑ v ∈ Y, z v) := by
  let f := charge S Y U (spill c S D b)
  have r (w) (hw : w ∈ Y ∩ T) :
      (∑ v ∈ (Y ∩ T).filter (fun v => w ≠ v ∧ c w v ∉ D w ∪ B), z v) ≤ M*A + f w :=
    (sum_le_sum_of_subset (filter_subset_filter _ inter_subset_left)).trans
      (row w (mem_inter.mp hw).1)
  have pay : (∑ w ∈ Y ∩ T, z w * f w) ≤ (∑ v ∈ Y, z v) * (2*q*(2*q)*A) := by
    unfold f
    rw [charge_flip, ← F.total hy, sum_mul]
    apply sum_le_sum
    intro u _
    apply Nat.mul_le_mul_left
    exact (sum_le_sum_of_subset inter_subset_right).trans
      (spill_bound F.caps F.lists (fun _ hw => F.size hw) u)
  have sub : (∑ v ∈ Y ∩ T, z v) ≤ ∑ v ∈ Y, z v := sum_le_sum_of_subset inter_subset_left
  apply (energy (D := fun w => D w ∪ B) F.caps r).trans
  linarith only [pay,Nat.mul_le_mul_left (M*A) sub]

private lemma restrict_total (T Y : Finset V) (g : V → ℕ) :
    (∑ v ∈ Y, if v ∈ T then g v else 0) = ∑ v ∈ Y ∩ T, g v := by
  rw [← sum_filter,filter_mem_eq_inter]

private lemma bad_sum (c : V → V → C) (D : V → Finset C) (z : V → ℕ)
    (ht : T ⊆ S)
    (disj : ∀ f : V → ℕ, (∑ L ∈ J, ∑ v ∈ X L, f v) ≤ ∑ v ∈ S, f v) :
    (∑ L ∈ J, bad c D z (X L ∩ T)) ≤ bad c D z T := by
  let r (w v : V) :=
    if w = v ∨ (c w v ∈ D w ∧ c w v ∈ D v) then z w*z v else 0
  have total := disj (fun w => if w ∈ T then ∑ v ∈ T, r w v else 0)
  simp only [restrict_total,inter_eq_right.mpr ht] at total
  apply le_trans _ total
  exact sum_le_sum fun L _ => sum_le_sum fun w _ =>
    sum_le_sum_of_subset (f := r w) inter_subset_right

/-- Every induced vertex set inherits a weighted square bound. The
off-diagonal loss uses the total weight in the ambient graph. -/
theorem local_square (F : Links c S B D b A q U z) (ht : T ⊆ S)
    (part : ∀ L ∈ J, X L ⊆ S)
    (cover : ∀ f : V → ℕ, (∀ v ∈ S, height c S D v < 100*q^2*b → f v = 0) →
      (∑ L ∈ J, ∑ v ∈ X L, f v) = ∑ v ∈ S, f v)
    (disj : ∀ f : V → ℕ, (∑ L ∈ J, ∑ v ∈ X L, f v) ≤ ∑ v ∈ S, f v)
    (row : ∀ L ∈ J, ∀ w ∈ X L,
      (∑ v ∈ (X L).filter (fun v => w ≠ v ∧ c w v ∉ D w ∪ B), z v) ≤
        M*A + charge S (X L) U (spill c S D b) w) :
    (∑ w ∈ T, z w)^2 ≤ J.card*bad c (fun w => D w ∪ B) z T +
      (J.card*(2*(M+2*q*(2*q))))*A*(∑ v ∈ S, z v) := by
  have zz (v : V) (hv : v ∈ S) (low : height c S D v < 100*q^2*b) : z v = 0 := by
    rw [F.weight,F.high v hv low,card_empty]
  have keep := cover (fun v => if v ∈ T then z v else 0)
    (fun v hv low => by simp [zz v hv low])
  simp only [restrict_total,inter_eq_right.mpr ht] at keep
  have all := sum_le_sum (s := J) (fun L hL => part_square F (part _ hL) (row _ hL) T)
  rw [sum_add_distrib, ← mul_sum, cover _ zz] at all
  have C := sum_mul_sq_le_sq_mul_sq J (fun _ => 1 : ℕ → ℕ) (fun L => ∑ v ∈ X L ∩ T, z v)
  simp only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one,keep] at C
  apply C.trans
  apply (Nat.mul_le_mul_left _ all).trans
  rw [mul_add]
  apply Nat.add_le_add (Nat.mul_le_mul_left _ (bad_sum c (fun w => D w ∪ B) z ht disj))
  exact le_of_eq (by ring)

end Rainbow.Layer
