import Rainbow.Capacity100

open Finset Filter
namespace Rainbow.Substitution
open Ranks
variable {k n M z h B r x : ℕ}

/-- A geometric schedule with gain z. Its first positive index absorbs
the fixed multiplicative cost of the prescribed band for k. -/
theorem steps (hk : 1 ≤ k) (mp : 1 ≤ M) (mz : M ≤ z) (hh : 1 ≤ h)
    (cover : k ≤ M*z^h) (room : (4*h+5)*k*z ≤ n)
    (e : Fin k → ℕ) (he : (∑ i, e i) = n.choose 2) :
    ∃ c : Fin n → Fin n → Fin k, Matches e c ∧
      ∀ m < h, ∀ L ≥ 1, (EvenScale.centres c univ (m+1) L).card ≤ M*z^(h-(m+1)) := by
  let g := fun i : ℕ => if i=0 then 1 else M*z^(i-1)
  let w := fun i => min k (g i)
  let N := 4*k*z
  have zp := mp.trans mz
  have pair (i) : g i ≤ g (i+1) ∧ g (i+1) ≤ z*g i := by
    cases i with
    | zero => simpa [g] using And.intro mp mz
    | succ i =>
      have a : g (i+1+1) = z*g (i+1) := by simp [g,pow_succ];ring
      rw [a]
      exact ⟨Nat.le_mul_of_pos_left _ zp,le_rfl⟩
  have mono : Monotone w := monotone_nat_of_le_succ fun i => min_le_min_left k (pair i).1
  have wk (i) : w i ≤ k := min_le_left ..
  have start : w 0 = 1 := by simpa [g,w] using min_eq_right hk
  have ratio (i) : k*w (i+1) ≤ N*w i := by
    have p : w (i+1) ≤ z*w i := by
      by_cases l : k ≤ g i
      · rw [show w i=k from min_eq_left l]
        exact (wk _).trans (Nat.le_mul_of_pos_left _ zp)
      rw [show w i=g i from min_eq_right (by omega)]
      exact (min_le_right ..).trans (pair i).2
    apply le_trans (Nat.mul_le_mul_left k p)
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by unfold N;linarith only [Nat.zero_le (k*z)])
  have big : k*k ≤ N*w h := by
    have endpt : w (h+1)=k := by
      unfold w g
      exact min_eq_left (by simpa using cover)
    simpa only [endpt] using ratio h
  have nk := Nat.le_mul_of_pos_right k zp
  have fit : w h + h*N + N ≤ n := by
    unfold N
    linarith only [room,nk,wk h]
  obtain ⟨c,s,p⟩ := emptySquare hk hh mono start (by unfold N;linarith) ratio big fit e he
  refine ⟨c,s,?_⟩
  intro m lt L hl
  apply le_trans (p m lt.le _ hl)
  apply (min_le_right k (g (h-m))).trans
  simp only [g,if_neg (by omega : h-m ≠ 0),Nat.sub_sub]
  exact le_rfl

noncomputable def divisor (r B : ℕ) := (4*(2*r+1)+5)*B
noncomputable def factor (r B : ℕ) := B*(2*divisor r B)^(2*r+1)

theorem schedule (bp : 1 ≤ B) (hk : 1 ≤ k)
    (huge : divisor r B * factor r B ≤ x^2)
    (ub : k ≤ B*bulk r x)
    (e : Fin k → ℕ) (he : (∑ i, e i) = (size r x).choose 2) :
    ∃ c : Fin (size r x) → Fin (size r x) → Fin k, Matches e c ∧
      ∀ j < r, ∀ L ≥ 1, (EvenScale.centres c univ (r-j) L).card ≤ factor r B*quota r x j := by
  let H := 2*r+1
  let D := divisor r B
  let z := x^2/D
  have dp : 0 < D := by unfold D divisor;positivity
  have mp : 1 ≤ factor r B := show 0 < factor r B by unfold factor divisor;positivity
  have mz : factor r B ≤ z := (Nat.le_div_iff_mul_le dp).mpr (by rw [mul_comm]; exact huge)
  have zp := mp.trans mz
  have dz : D*z ≤ x^2 := Nat.mul_div_le _ _
  have sizez : x^2 ≤ 2*D*z := by
    have a := Nat.mod_add_div (x^2) D
    have b := Nat.mod_lt (x^2) dp
    change x^2%D+D*z=x^2 at a
    linarith only [a,b,Nat.le_mul_of_pos_right D zp]
  have cover : k ≤ factor r B*z^H := by
    apply ub.trans
    unfold factor
    rw [mul_assoc,← mul_pow]
    apply Nat.mul_le_mul_left
    unfold bulk
    rw [show 4*r+2=2*H by unfold H;omega,pow_mul]
    exact Nat.pow_le_pow_left sizez _
  have room : (4*H+5)*k*z ≤ size r x := by
    apply (Nat.mul_le_mul_right z (Nat.mul_le_mul_left _ ub)).trans
    have eq : (4*H+5)*(B*bulk r x)*z = bulk r x*(D*z) := by
      change (4*H+5)*(B*bulk r x)*z = bulk r x*((4*H+5)*B*z)
      ring
    rw [eq]
    apply (Nat.mul_le_mul_left _ dz).trans
    unfold bulk size
    rw [← pow_add,show 4*r+2+2=4*r+4 by omega]
  obtain ⟨c,s,p⟩ := steps hk mp mz (by unfold H;omega : 1 ≤ H) cover room e he
  refine ⟨c,s,?_⟩
  intro j lt L hl
  have t := p (r-j-1) (by unfold H;omega) L hl
  rw [show r-j-1+1 = r-j by omega] at t
  apply le_trans t
  apply Nat.mul_le_mul_left
  apply le_trans (Nat.pow_le_pow_left (Nat.div_le_self (x^2) D) _)
  unfold quota
  rw [← pow_mul,show 2*(H-(r-j)) = 2*r+2+2*j by unfold H;omega]

end Rainbow.Substitution
