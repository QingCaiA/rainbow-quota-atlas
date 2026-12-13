import Rainbow.Law110

open Filter
namespace Rainbow.Directions
variable {p : Pattern} {m a b u v : ℕ}

/-- An integer form of growth of order k^(b/a). -/
def Order (g : ℕ → ℕ) (b a : ℕ) :=
  ∃ D E : ℕ, ∀ᶠ k in atTop, k^b ≤ D*(g k)^a ∧ (g k)^a ≤ E*k^b

lemma compare {C : ℕ} (h : ∀ᶠ k : ℕ in atTop, k^a ≤ C*k^b) : a ≤ b := by
  by_contra! no
  obtain ⟨k,small,large⟩ := (h.and (eventually_gt_atTop C)).exists
  have q : k^(b+1) ≤ k^a := Nat.pow_le_pow_right (by omega) no
  rw [pow_succ'] at q
  exact (not_lt_of_ge (q.trans small)) (Nat.mul_lt_mul_of_pos_right large (pow_pos (by omega : 0 < k) b))

lemma compareOrder {g : ℕ → ℕ} (x : Order g b a) (y : Order g u v) : b*v ≤ u*a := by
  obtain ⟨D,_,h⟩ := x
  obtain ⟨_,E,z⟩ := y
  apply compare (C:=D^v*E^a)
  filter_upwards [h,z] with k l r
  have m := Nat.pow_le_pow_left l.1 v
  have n := Nat.pow_le_pow_left r.2 a
  rw [mul_pow,← pow_mul,← pow_mul,mul_comm a v] at m
  rw [mul_pow,← pow_mul,← pow_mul] at n
  rw [mul_assoc]
  exact m.trans (Nat.mul_le_mul_left _ n)

theorem fixed (valid : Valid p) (mp : 1 ≤ m) :
    Order (threshold p m) (power p m+1) (power p m) := by
  refine ⟨unit p*m,multiplier p^power p m,?_⟩
  filter_upwards [eventually_ge_atTop (dilation p^(2*p.r)),eventually_ge_atTop (unit p*m)]
    with k a b
  obtain ⟨_,l,h⟩ := powerLaw valid mp a b
  exact ⟨l.le,(Nat.le_mul_of_pos_left _ mp).trans h⟩

theorem numerator (valid : Valid p) (mp : 1 ≤ m)
    (cop : Nat.Coprime u v) (h : Order (threshold p m) (v+u) v) :
    u=1 ∧ v=power p m := by
  have q := fixed valid mp
  have eq := le_antisymm (compareOrder h q) (compareOrder q h)
  have mul : u*power p m = v := by linarith only [eq]
  have one : u=1 := (Nat.gcd_eq_left (show u ∣ v from ⟨_,mul.symm⟩)).symm.trans cop
  rw [one,one_mul] at mul
  exact ⟨one,mul.symm⟩

theorem excluded (valid : Valid p) (mp : 1 ≤ m) : ¬Order (threshold p m) 13 11 := by
  intro g
  have := numerator valid mp (by decide : Nat.Coprime 2 11) g
  omega

end Rainbow.Directions
