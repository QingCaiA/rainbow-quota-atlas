import Rainbow.Scale
import Rainbow.TwoPalettes
import Mathlib.Data.Nat.Sqrt

open Filter Real
namespace Rainbow.ChainRate

private lemma rounded {n k a b : ℕ} (hk : 1 ≤ k) (hn : 2*k ≤ n)
    (ap : 1 ≤ a) (ab : a ≤ b) (bk : b ≤ k)
    (width : a*n ≤ b^2) (square : n^2 ≤ b^2*a)
    (logs : ((n^2/k+1:ℕ):ℝ)*(1+log n) ≤ (b:ℝ)*a) :
    ∃ d, Sizes n a b d (n^2/k+1) := by
  let A := n^2/k+1
  let d := Nat.sqrt (b*a)+1
  have bp := ap.trans ab
  have dp : 1 ≤ d := Nat.succ_pos _
  have low : b*a ≤ d^2 := by rw [sq];exact (Nat.lt_succ_sqrt _).le
  have hi : d^2 ≤ 4*b*a := by
    have sj := Nat.sqrt_le (b*a)
    have pos : 1 ≤ Nat.sqrt (b*a) := Nat.le_sqrt.mpr (by rw [one_mul]; exact Nat.mul_pos bp ap)
    have x := Nat.pow_le_pow_left (show d ≤ 2*Nat.sqrt (b*a) by unfold d;omega) 2
    rw [mul_pow,sq (Nat.sqrt _)] at x
    linarith only [x,sj]
  have ad : a ≤ d := by
    apply le_of_not_gt
    intro worse
    linarith only [Nat.pow_lt_pow_left worse (by decide : 2 ≠ 0),low,Nat.mul_le_mul_right a ab]
  have na : n ≤ A := Nat.le_succ_of_le ((Nat.le_div_iff_mul_le hk).mpr
    (by rw [sq];exact Nat.mul_le_mul_left _ (by omega)))
  have da : d ≤ A := by
    have m : d ≤ 2*k := by
      apply le_of_not_gt
      intro worse
      linarith only [Nat.pow_lt_pow_left worse (by decide : 2 ≠ 0),hi,Nat.mul_le_mul bk (ab.trans bk)]
    omega
  have an : A ≤ b*a := by
    have hp : 1 ≤ (1:ℝ)+log n :=
      le_add_of_nonneg_right (log_nonneg (by exact_mod_cast (show 1 ≤ n by omega)))
    exact_mod_cast (show (A:ℝ) ≤ (b:ℝ)*a from
      (le_mul_of_one_le_right (Nat.cast_nonneg A) hp).trans logs)
  refine ⟨d,ap,ab,ad,by omega,da,an.trans low,
    an.trans (by rw [sq];exact Nat.mul_le_mul_left _ ab),na,?_,?_,hi,width,logs⟩
  · linarith only [Nat.mul_le_mul_right b (square.trans (Nat.mul_le_mul_left (b^2) ab))]
  · linarith only [Nat.mul_le_mul_right a square,Nat.pow_le_pow_left low 2]

private lemma estimate {k n b a : ℕ} {q : ℝ} (hk : 1 ≤ k) (hn : 2*k ≤ n)
    (bk : b ≤ k) (hl : 1 ≤ log k) (left : q^2*log k ≤ a)
    (size : 4*(n:ℝ) ≤ b*q) (hq : 1 ≤ q) (cube : q^3 ≤ k) :
    ((n^2/k+1:ℕ):ℝ)*(1+log n) ≤ (b:ℝ)*a := by
  let A := n^2/k+1
  have bound : A*k ≤ 2*n^2 := by
    have x := Nat.div_mul_le_self (n^2) k
    have y : k ≤ n^2 := by rw [sq];exact le_trans (by omega : k ≤ n) (Nat.le_mul_of_pos_left _ (by omega))
    unfold A
    rw [add_mul,one_mul]
    omega
  have kp : 0 < (k:ℝ) := by positivity
  have ek : (b:ℝ) ≤ k := by exact_mod_cast bk
  have nk : (n:ℝ) ≤ (k:ℝ)^2 := by
    have qk : q ≤ k := le_trans (by simpa using
      (pow_le_pow_right₀ hq (by decide : 1 ≤ 3))) cube
    linarith only [size,mul_le_mul ek qk (by linarith) kp.le,sq_nonneg (k:ℝ)]
  have logn := log_le_log (by exact_mod_cast (show 0 < n by omega)) nk
  rw [log_pow] at logn
  norm_num at logn
  have ak : (A:ℝ)*k ≤ 2*(n:ℝ)^2 := by exact_mod_cast bound
  have bp : 0 ≤ (b:ℝ) := by positivity
  have le : 8*((A:ℝ)*k) ≤ (b:ℝ)^2*q^2 := by
    linarith only [ak,pow_le_pow_left₀ (by positivity) size 2]
  have x : (A:ℝ)*k*(1+log n) ≤ (b:ℝ)^2*a := by
    linarith only [mul_le_mul_of_nonneg_left (show 1+log n ≤ 8*log k by linarith)
      (by positivity : (0:ℝ) ≤ (A:ℝ)*k),mul_le_mul_of_nonneg_right le (by linarith : 0 ≤ log k),
      mul_le_mul_of_nonneg_left left (sq_nonneg (b:ℝ))]
  apply le_of_mul_le_mul_right _ kp
  linarith only [x,mul_le_mul_of_nonneg_right ek (by positivity : (0:ℝ) ≤ b*a)]

/-- Two integer scales survive all rounding, uniformly for every sufficiently
large k. The divisor is independent of the host and colouring. -/
theorem parameters (H : ℕ) :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop,
      let n := ⌊rate k/L⌋₊
      ∃ a b d, 1 ≤ k ∧ 2*k ≤ n ∧ b ≤ k ∧ H*b < k/4 ∧ Sizes n a b d (n^2/k+1) := by
  let P := 8*(H+1)
  let L := 16*P^2
  have pp : 1 ≤ P := by unfold P;omega
  have pl : 0 < L := by unfold L;positivity
  have small : 8*P ≤ L := by unfold L;nlinarith
  refine ⟨L,pl,?_⟩
  have logs : Tendsto (fun k : ℕ => log k) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [regular,logs.eventually (eventually_ge_atTop (2*(L:ℝ))),
    eventually_ge_atTop P] with k h l pk
  let n := ⌊rate k/L⌋₊
  let b := k/P
  let q := unit k
  let a := ⌈q^2*log k⌉₊
  have hk := h.pos
  have ql : 2*(L:ℝ) ≤ q := l.trans h.upper
  have qp : 1 ≤ q := le_trans (by norm_num) h.big
  have bp : 1 ≤ b := (Nat.le_div_iff_mul_le pp).mpr (by simpa)
  have bk : b ≤ k := Nat.div_le_self _ _
  have kb : k ≤ 2*P*b := by
    have x : k < k/P*P+P := Nat.lt_div_mul_add pp
    have y := Nat.le_mul_of_pos_right P bp
    change k ≤ 2*P*(k/P)
    unfold b at y
    linarith only [x,y]
  have save : H*b < k/4 := by
    have t : P*b ≤ k := Nat.mul_div_le _ _
    have z := Nat.zero_le (H*b)
    have t' : 4*(H*b+1) ≤ k := by unfold P at t;linarith only [t,z,bp]
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr (by linarith)
  have lp : 0 < (L:ℝ) := by positivity
  have hn : 2*k ≤ n := by
    apply Nat.le_floor
    rw [le_div_iff₀ lp]
    unfold rate
    push_cast
    change 2*(k:ℝ)*L ≤ k*q
    linarith only [mul_le_mul_of_nonneg_left ql (Nat.cast_nonneg k)]
  have ht : (n:ℝ)*L ≤ k*q :=
    (le_div_iff₀ lp).mp (Nat.floor_le (show 0 ≤ rate k / L by unfold rate;positivity))
  have kp : 0 < (k:ℝ) := by positivity
  have pr : (1:ℝ) ≤ P := by exact_mod_cast pp
  have sr : 8*(P:ℝ) ≤ L := by exact_mod_cast small
  have kr : (k:ℝ) ≤ 2*P*b := by exact_mod_cast kb
  have logp := h.lower
  have aa : q^2*log k ≤ (a:ℝ) := Nat.le_ceil _
  have a1 : 1 ≤ q^2*log k := one_le_mul_of_one_le_of_one_le (one_le_pow₀ qp) logp
  have ap : 1 ≤ a := by exact_mod_cast a1.trans aa
  have aq : (a:ℝ)*q ≤ 2*k := by
    have lo : (a:ℝ) < q^2*log k+1 := Nat.ceil_lt_add_one (by positivity)
    have eq : q^3*log k = k := h.eq
    linarith only [eq,mul_le_mul_of_nonneg_right (show (a:ℝ) ≤ 2*(q^2*log k)
      by linarith) (by positivity : 0 ≤ q)]
  have ab : a ≤ b := by
    have qq : 4*(P:ℝ) ≤ q := by linarith
    exact_mod_cast (show (a:ℝ) ≤ b by
      apply le_of_mul_le_mul_right _ (by positivity : 0 < (P:ℝ))
      linarith only [kr,aq,mul_le_mul_of_nonneg_left qq (Nat.cast_nonneg a)])
  have sz : 4*(n:ℝ) ≤ b*q := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (P:ℝ))
    linarith only [ht,mul_le_mul_of_nonneg_left sr (Nat.cast_nonneg n),
      mul_le_mul_of_nonneg_right kr (by positivity : 0 ≤ q)]
  have ww : a*n ≤ b^2 := by
    have el : (L:ℝ) = 16*(P:ℝ)^2 := by unfold L;push_cast;rfl
    exact_mod_cast (show (a:ℝ)*n ≤ (b:ℝ)^2 by
      apply le_of_mul_le_mul_right _ lp
      rw [el] at ht ⊢
      linarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg a),
        mul_le_mul_of_nonneg_left aq kp.le,pow_le_pow_left₀ kp.le kr 2,sq_nonneg ((P:ℝ)*b)])
  have ns : n^2 ≤ b^2*a := by
    have q2 : q^2 ≤ (a:ℝ) := (le_mul_of_one_le_right (sq_nonneg _) logp).trans aa
    exact_mod_cast (show (n:ℝ)^2 ≤ (b:ℝ)^2*a by
      linarith only [pow_le_pow_left₀ (by positivity) sz 2,
        mul_le_mul_of_nonneg_left q2 (sq_nonneg (b:ℝ)),sq_nonneg (n:ℝ)])
  obtain ⟨d,g⟩ := rounded hk hn ap ab bk ww ns (estimate hk hn bk logp aa sz qp h.cube)
  exact ⟨a,b,d,hk,hn,bk,save,g⟩

end Rainbow.ChainRate
