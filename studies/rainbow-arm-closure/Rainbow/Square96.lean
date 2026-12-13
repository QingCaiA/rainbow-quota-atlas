import Rainbow.Batches
import Rainbow.Paint
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Finset
namespace Rainbow.Spectrum
open Cascade
open Nested Long Cuts
variable {k n r R : ℕ} {w : ℕ → ℕ}

structure SquareWidths (k r R : ℕ) (w : ℕ → ℕ) : Prop where
  pos : 1 ≤ R
  mono : Monotone w
  start : w 0 = 1
  grow : ∀ i, w (i+1) ≤ R*w i
  endpt : w (2*r+2) = k
  product : w (r+2) * w (r+2) ≤ 4*k*R^2

noncomputable def exponent (r : ℕ) : ℝ := 1 + 1 / (2*(r:ℝ)+2)

lemma chooseSquareWidths (r : ℕ) (hk : 1 ≤ k) :
    ∃ R w, SquareWidths k r R w ∧ (↑(k*R:ℕ) : ℝ) ≤ 2*(k:ℝ)^exponent r := by
  let x : ℝ := (k:ℝ)^(1/(2*(r:ℝ)+2))
  have one : 1 ≤ x := Real.one_le_rpow (by exact_mod_cast hk) (by positivity)
  have xp : 0 < x := by linarith
  have eq : x^(2*r+2) = k := by
    unfold x
    rw [← Real.rpow_mul_natCast (by positivity)]
    push_cast
    rw [one_div,inv_mul_cancel₀ (by positivity),Real.rpow_one]
  let R := ⌈x⌉₊
  let w := fun i : ℕ => ⌈x^i⌉₊
  have xl : x ≤ R := Nat.le_ceil _
  have lo (i) : x^i ≤ w i := Nat.le_ceil _
  have hi (i) : (w i:ℝ) ≤ 2*x^i := by
    unfold w
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ x^i),one_le_pow₀ (n:=i) one]
  refine ⟨R,w,⟨by exact_mod_cast one.trans xl,?_,by simp [w],?_,by simp [w,eq],?_⟩,?_⟩
  · exact fun i j ij => Nat.ceil_mono (pow_le_pow_right₀ one ij)
  · intro i
    apply Nat.ceil_le.mpr
    push_cast
    rw [pow_succ',mul_comm (R:ℝ)]
    exact (mul_comm _ _).le.trans (mul_le_mul (lo i) xl xp.le (by positivity))
  · have h := mul_le_mul (hi (r+2)) (hi (r+2)) (by positivity) (by positivity)
    have e : (2*x^(r+2))*(2*x^(r+2)) = 4*k*x^2 := by
      rw [mul_mul_mul_comm,← pow_add,show r+2+(r+2)=2*r+2+2 by omega,pow_add x (2*r+2),eq]
      ring
    rw [e] at h
    have h' := h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ xp.le xl 2) (by positivity))
    exact_mod_cast h'
  · rw [exponent,Real.rpow_add (by positivity : 0 < (k:ℝ)),Real.rpow_one,Nat.cast_mul]
    have hi1 := hi 1
    simp only [pow_one,w] at hi1
    change (k:ℝ) * R ≤ 2*((k:ℝ)*x)
    linarith only [mul_le_mul_of_nonneg_left hi1 (Nat.cast_nonneg k)]

lemma squareCost (h : SquareWidths k r R w) (hk : 1 ≤ k) (hn : 8*k*R ≤ n) :
    k*toll (w (r+2)) (w (r+2)) < edges n := by
  have sv : w (r+2) ≤ w (r+2) := le_rfl
  have cost : toll (w (r+2)) (w (r+2)) ≤ 4*k*R^2 := by
    apply le_trans _ h.product
    unfold toll
    linarith only [twice (w (r+2)),congrArg (w (r+2)*·) (Nat.sub_add_cancel sv),
      Nat.zero_le (w (r+2)),Nat.zero_le (w (r+2)*w (r+2))]
  have p := Nat.mul_pos hk h.pos
  have b : 8*(k*R) ≤ n := by linarith only [hn]
  have l := Nat.mul_le_mul_right n (show 2 ≤ n by omega)
  linarith only [twice n,l,Nat.mul_le_mul b b,Nat.mul_le_mul_left k cost,Nat.mul_pos p p]

theorem squarePlan (h : SquareWidths k r R w) (hr : 1 ≤ r) (hk : 1 ≤ k)
    (hn : (8*r+9)*k*R ≤ n) (e : Money k) (he : (∑ i, e i) = edges n) :
    ∃ (j : Fin k) (x : ℕ) (f : Money k),
      n = w (2*r+1)+x ∧ Ledger w (w (2*r+1)) (w (r+2)) (w (r+2)) 1 x f ∧
      ∀ l, f l + (if l=j then toll (w (r+2)) (w (r+2)) else 0) = e l := by
  let N := 4*k*R
  let u := w (2*r+1)
  let v := w (r+2)
  let s := w (r+2)
  have sv : s ≤ v := le_rfl
  have vu : v ≤ u := h.mono (by omega)
  have uk : u ≤ k := (h.mono (Nat.le_succ _)).trans_eq h.endpt
  have nk : k ≤ k*R := Nat.le_mul_of_pos_right _ h.pos
  have fit : u + (2*r+1)*N + N ≤ n := by unfold N;linarith only [hn,uk,nk]
  let x := n - (u + (2*r+1)*N)
  have nx : N ≤ x := by unfold x;omega
  have ex : n = u + (x+(2*r+1)*N) := by unfold x;omega
  have bn : 4*k ≤ N := Nat.le_mul_of_pos_right _ h.pos
  have ratio (i) : k*w (i+1) ≤ N*w i := by
    apply (Nat.mul_le_mul_left _ (h.grow i)).trans
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by unfold N;linarith only [Nat.zero_le (k*R)])
  have big : k*k ≤ x*u := by
    have q := ratio (2*r+1)
    rw [h.endpt] at q
    exact q.trans (Nat.mul_le_mul_right _ nx)
  have lock : k*toll v s < ∑ i, e i := by
    rw [he]
    exact squareCost h hk ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))).trans hn)
  obtain ⟨j,hj⟩ := afford lock
  have fitj : toll v s ≤ e j := by omega
  have split : edges n = Long.seed u v s + bill u (x+(2*r+1)*N) + toll v s := by
    have hv := cross s (v-s)
    rw [Nat.add_sub_of_le sv] at hv
    have hu := cross v (u-v)
    rw [Nat.add_sub_of_le vu] at hu
    rw [ex,cross,hu,hv,Long.seed,bill,bill,toll]
    ring
  exact ⟨j,_,_,ex,payments hk bn nx h.start h.mono ratio (by omega) vu big
    (spend e j (toll v s)) (by change _ = Long.seed u v s + bill u (x+(2*r+1)*N);have := spent fitj;omega),refund fitj⟩

end Rainbow.Spectrum
