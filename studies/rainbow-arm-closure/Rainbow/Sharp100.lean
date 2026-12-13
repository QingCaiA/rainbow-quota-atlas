import Rainbow.Widths100

/-! An integer-power formulation. The hard vector forces all populations
jointly. The protecting realization controls all of them jointly. -/
open Finset Filter
namespace Rainbow.Substitution
open Ranks
variable {r k x j P B : ℕ}

theorem bracket (r P T : ℕ) (hp : 1 ≤ P) :
    ∀ᶠ k : ℕ in atTop, ∃ x : ℕ, T+1 ≤ x ∧ P*bulk r x ≤ k ∧
      k ≤ (P*2^(4*r+2))*bulk r x := by
  classical
  filter_upwards [eventually_ge_atTop (P*bulk r (T+1))] with k big
  have existsX : ∃ y, k < P*bulk r (y+1) := by
    refine ⟨k,?_⟩
    apply lt_of_lt_of_le (Nat.lt_succ_self k)
    apply le_trans _ (Nat.le_mul_of_pos_left _ hp)
    simpa only [pow_one] using (Nat.pow_le_pow_right (Nat.succ_pos k) (show 1 ≤ 4*r+2 by omega))
  let x := Nat.find existsX
  have hi : k < P*bulk r (x+1) := Nat.find_spec existsX
  have lo : T+1 ≤ x := by
    by_contra! small
    have l : bulk r (x+1) ≤ bulk r (T+1) := Nat.pow_le_pow_left small _
    exact (not_lt_of_ge ((Nat.mul_le_mul_left P l).trans big)) hi
  refine ⟨x,lo,?_,?_⟩
  · have h := Nat.find_min existsX (m:=x-1) (show x-1 < x by omega)
    rw [show x-1+1 = x by omega] at h
    exact le_of_not_gt h
  apply hi.le.trans
  rw [mul_assoc P,bulk,bulk,← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

/-- Compare n and every population scale directly to powers of k. -/
theorem integralRates (lo : bulk r x ≤ k) (hi : k ≤ B*bulk r x) :
    (size r x)^(2*r+1) ≤ k^(2*r+2) ∧
    k^(2*r+2) ≤ B^(2*r+2)*(size r x)^(2*r+1) ∧
    ∀ j < r, (quota r x j)^(2*r+1) ≤ k^(r+1+j) ∧
      k^(r+1+j) ≤ B^(r+1+j)*(quota r x j)^(2*r+1) := by
  have a : (size r x)^(2*r+1) = (bulk r x)^(2*r+2) := by
    unfold size bulk
    rw [← pow_mul,← pow_mul]
    ring
  rw [a,← mul_pow]
  refine ⟨Nat.pow_le_pow_left lo _,Nat.pow_le_pow_left hi _,?_⟩
  intro i _
  have b : (quota r x i)^(2*r+1) = (bulk r x)^(r+1+i) := by
    unfold quota bulk
    rw [← pow_mul,← pow_mul]
    ring
  rw [b,← mul_pow]
  exact ⟨Nat.pow_le_pow_left lo _,Nat.pow_le_pow_left hi _⟩

lemma factorPos (r B : ℕ) (p : 1 ≤ B) : 1 ≤ factor r B :=
  show 0 < factor r B by unfold factor divisor;positivity

theorem sharp (hr : 2 ≤ r) (L R : ℕ) :
    ∃ B M : ℕ, 1 ≤ B ∧ 1 ≤ M ∧ ∀ᶠ k : ℕ in atTop, ∃ x : ℕ, 1 ≤ x ∧
      bulk r x ≤ k ∧ k ≤ B*bulk r x ∧
      (∃ e : Fin k → ℕ, (∑ i, e i) = (size r x).choose 2 ∧
        (∃ c : Fin (size r x) → Fin (size r x) → Fin k, Matches e c) ∧
        ∀ c : Fin (size r x) → Fin (size r x) → Fin k, Matches e c → Reservoirs c univ r x L R) ∧
      ∀ e : Fin k → ℕ, (∑ i, e i) = (size r x).choose 2 →
        ∃ c : Fin (size r x) → Fin (size r x) → Fin k, Matches e c ∧
          ∀ j < r, ∀ a ≥ 1, (EvenScale.centres c univ (r-j) a).card ≤ M*quota r x j := by
  let b := labels r (L+6*r) + 2*R
  let P := 2*(r+1)*b+2
  let B := P*2^(4*r+2)
  let M := factor r B
  let T := 2*B + divisor r B * M
  have bp : 1 ≤ b := (labels_pos ..).trans (Nat.le_add_right ..)
  have pp : 1 ≤ P := by unfold P;omega
  have ub : 1 ≤ B := Nat.mul_pos pp (pow_pos (by decide : 0 < (2:ℕ)) _)
  have mp : 1 ≤ M := factorPos r B ub
  refine ⟨B,M,ub,mp,?_⟩
  filter_upwards [bracket r P T pp,eventually_ge_atTop 1] with k ex hk
  obtain ⟨x,large,lo,hi⟩ := ex
  have px : 1 ≤ x := by omega
  have sq : T ≤ x^2 := (show T ≤ x by omega).trans (by simpa using Nat.pow_le_pow_right px (by decide : 1 ≤ 2))
  have fit : 2*k ≤ size r x := by
    apply (Nat.mul_le_mul_left 2 hi).trans
    change 2*(B*bulk r x) ≤ size r x
    rw [← mul_assoc,mul_comm (2*B)]
    apply (Nat.mul_le_mul_left _ (show 2*B ≤ x^2 by unfold T at sq;omega)).trans
    unfold bulk size;rw [← pow_add,show 4*r+2+2=4*r+4 by omega]
  have huge : divisor r B*factor r B ≤ x^2 :=
    (Nat.le_add_left _ (2*B)).trans sq
  refine ⟨x,px,(Nat.le_mul_of_pos_left _ pp).trans lo,hi,?_,fun e he => schedule ub hk huge hi e he⟩
  obtain ⟨e,sum,can,all⟩ := stock_vector (r:=r) (x:=x) (k:=k) (R:=0) hr bp px (by omega) lo fit
  refine ⟨e,sum,can,?_⟩
  intro c p
  apply simultaneous hr px
  simpa only [sdiff_empty] using all c p.1 p.2 ∅ (by simp)

end Rainbow.Substitution
