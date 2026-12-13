import Rainbow.Observer

/-!
# Sum over the observers

Multiply the global inequality by twice the total weight and apply
the elementary quadratic inequality to each observation. This lets the
second moment estimates pay for the first moment, without a further
factor from the number of layers.
-/

open Finset
namespace Rainbow.Layer

variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {c : V → V → C} {D : V → Finset C} {S : Finset V} {B : Finset C}
  {z m : V → ℕ} {b A K Z q R T p : ℕ}

theorem finish (H : Caps c S B b A) (G : Lists c S q D b)
    (hz : ∀ w ∈ S, z w ≤ K*b) (hm : ∀ u ∈ S, m u*b ≤ K*A)
    (sz : (∑ w ∈ S, z w) = Z) (sm : (∑ u ∈ S, m u) = Z) (ha : b ≤ A)
    (cross : Z^2 ≤ R*b^2*Z + T*A*Z + 2*∑ u ∈ S, m u*(∑ w ∈ visible c S B D u, z w))
    (localBound : ∀ u ∈ S, (∑ w ∈ visible c S B D u, z w)^2 ≤
      p*bad c (fun w => D w ∪ B) z (visible c S B D u) + T*A*Z) :
    Z ≤ (2*R+1)*b^2 + (16*T+16*p*(K+6*q*K^2))*A := by
  rcases le_total Z (b^2) with small|big
  · exact small.trans ((Nat.le_mul_of_pos_left _ (by omega : 0 < 2*R+1)).trans
      (Nat.le_add_right _ _))
  let t := fun u => ∑ w ∈ visible c S B D u, z w
  let e := fun u => bad c (fun w => D w ∪ B) z (visible c S B D u)
  have obs : (∑ u ∈ S, m u * e u) ≤ (K+6*q*K^2)*A*Z*Z :=
    observer_bound H G hz hm sz sm big ha
  have step (u : V) (hu : u ∈ S) :
      4*Z*(m u*t u) ≤ (Z^2 + 4*T*A*Z)*m u + 4*p*(m u*e u) := by
    have h : (t u)^2 ≤ p*e u + T*A*Z := localBound u hu
    have quad : 4*Z*t u ≤ Z^2 + 4*(t u)^2 := by
      nlinarith only [sq_nonneg ((Z : ℤ) - 2*(t u : ℤ))]
    linarith only [Nat.mul_le_mul_left (m u) quad, Nat.mul_le_mul_left (m u) h]
  have total := sum_le_sum step
  rw [← mul_sum, sum_add_distrib, ← mul_sum, sm, ← mul_sum] at total
  change Z^2 ≤ R*b^2*Z + T*A*Z + 2*∑ u ∈ S, m u*t u at cross
  have zp : 0 < Z := lt_of_lt_of_le (pow_pos H.pos _) big
  apply Nat.le_of_mul_le_mul_right _ (show 0 < Z^2 from pow_pos zp _)
  linarith only [Nat.mul_le_mul_left (2*Z) cross, total, Nat.mul_le_mul_left (4*p) obs,
    Nat.zero_le (b^2*Z^2), Nat.zero_le (T*A*Z^2), Nat.zero_le (p*(K+6*q*K^2)*A*Z^2)]

end Rainbow.Layer
