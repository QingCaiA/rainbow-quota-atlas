import Rainbow.Critical110
import Rainbow.Spectrum110

open Finset Filter
namespace Rainbow.Directions
variable {g k D M x s a b t m f : ℕ} {p : Pattern}

lemma lowPower (kp : 0 < k) (h : k < D*(s*(2*x)^a)) (l : 20*k*x < g) :
    k^(a+1) < D*s*g^a := by
  rw [← mul_assoc] at h
  rw [pow_succ']
  apply (Nat.mul_lt_mul_of_pos_right h (pow_pos kp _)).trans_le
  rw [mul_assoc,← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (by linarith only [l,Nat.zero_le (k*x)] : 2*x*k ≤ g) _)

lemma highPower (h : s*x^a ≤ k) (l : g ≤ M*k*x) : s*g^a ≤ M^a*k^(a+1) := by
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left l _)).trans
  rw [pow_succ k]
  simp only [mul_pow]
  linarith only [Nat.mul_le_mul_left (M^a*k^a) h]

/-- Both upper inequalities and at least one matching lower inequality. -/
theorem envelope (valid : Valid p) (mp : 1 ≤ m)
    (large : dilation p^(2*p.r) ≤ k) (v : unit p*(t+1) ≤ k) (u : unit p*(m+f) ≤ k) :
    let g := start p m k t f
    let a := power p (m+f)
    (t+1)*g^p.r ≤ multiplier p^p.r*k^(p.r+1) ∧
    (m+f)*g^a ≤ multiplier p^a*k^(a+1) ∧
    (k^(p.r+1) < unit p*(t+1)*g^p.r ∨ k^(a+1) < unit p*(m+f)*g^a) := by
  obtain ⟨_,x,_,lo,hi,l,w⟩ := critical valid mp large v u
  have cp := (rate p (m+f)).2.2.1
  have kp := (Nat.mul_pos cp (Nat.succ_pos t)).trans_le v
  have pair := max_le_iff.mp ((Nat.le_mul_of_pos_left _ cp).trans lo)
  refine ⟨highPower pair.1 w,highPower pair.2 w,?_⟩
  unfold weight at hi
  rw [mul_max_of_nonneg _ _ (Nat.zero_le _),lt_max_iff] at hi
  exact hi.imp (fun i => lowPower kp i l) (fun i => lowPower kp i l)

lemma secondOnly (xp : 1 ≤ x) (sp : 1 ≤ s) (le : b ≤ a) :
    max ((0+1)*x^b) (s*x^a) = s*x^a := by
  exact max_eq_right (Nat.mul_le_mul sp (Nat.pow_le_pow_right xp le))

theorem coloursOnly (valid : Valid p) (mp : 1 ≤ m)
    (large : dilation p^(2*p.r) ≤ k) (u : unit p*(m+f) ≤ k) :
    let g := start p m k 0 f
    let a := power p (m+f)
    k^(a+1) < unit p*(m+f)*g^a ∧ (m+f)*g^a ≤ multiplier p^a*k^(a+1) := by
  have sp : 1 ≤ m+f := by omega
  have v := (Nat.mul_le_mul_left _ sp).trans u
  obtain ⟨_,x,xp,lo,hi,l,w⟩ := critical valid mp large (t:=0) v u
  obtain ⟨_,_,cp,le,_⟩ := rate p (m+f)
  have kp := (Nat.mul_pos cp sp).trans_le u
  have pair := max_le_iff.mp ((Nat.le_mul_of_pos_left _ cp).trans lo)
  unfold weight at hi
  rw [secondOnly (by omega : 1 ≤ 2*x) sp (show p.r ≤ power p (m+f) by omega)] at hi
  exact ⟨lowPower kp hi l,highPower pair.2 w⟩

theorem fixedErasure (valid : Valid p) (mp : 1 ≤ m) (f : ℕ) :
    Order (fun k => start p m k 0 f) (power p (m+f)+1) (power p (m+f)) := by
  refine ⟨unit p*(m+f),multiplier p^power p (m+f),?_⟩
  filter_upwards [eventually_ge_atTop (dilation p^(2*p.r)),eventually_ge_atTop (unit p*(m+f))]
    with k a b
  obtain ⟨l,h⟩ := coloursOnly valid mp a b
  exact ⟨l.le,(Nat.le_mul_of_pos_left _ (show 1 ≤ m+f by omega)).trans h⟩

theorem jump (valid : Valid p) (joint : p.double = true) :
    Order (threshold p 1) (2*p.r+2) (2*p.r+1) ∧
    Order (fun k => start p 1 k 0 1) (2*p.r+3) (2*p.r+2) ∧
    ¬ Order (fun k => start p 1 k 0 1) (2*p.r+2) (2*p.r+1) := by
  have a : Order (threshold p 1) (2*p.r+2) (2*p.r+1) := by
    simpa [power,Mode,Packing.exponent] using fixed valid le_rfl
  have b : Order (fun k => start p 1 k 0 1) (2*p.r+3) (2*p.r+2) := by
    simpa [power,Mode,Packing.exponent,joint] using fixedErasure valid le_rfl 1
  exact ⟨a,b,fun g => by linarith only [compareOrder g b]⟩

/-- One realization cuts all the indicated graphs at every depth. -/
theorem shields {r n : ℕ} (hr : 1 ≤ r) (xp : 1 ≤ x) (fit : x^r ≤ k)
    (hn : (8*r+12)*k*x ≤ n) (e : Fin k → ℕ) (sum : (∑ i, e i) = n.choose 2) :
    ∃ c : Fin n → Fin n → Fin k, Matches e c ∧
      ∃ Z : ℕ → Finset (Fin n), Antitone Z ∧ ∀ d ≤ r, 1 ≤ d →
        (Z d).card*x^d ≤ 2*k ∧
        (∀ q ≥ 1, pool c univ ∅ q d ⊆ Z d) ∧
        (∀ p : Pattern, Valid p → p.r=d → ∀ T P, ¬Copy c (univ \ Z d) p T P) := by
  obtain ⟨c,mt,Z,mono,law⟩ := Packing.nestedCuts hr xp fit hn e sum
  refine ⟨c,mt,Z,mono,?_⟩
  intro d dr pd
  obtain ⟨sz,root,v,_⟩ := law _ dr pd
  refine ⟨sz,fun q l => (subroots pd).trans (root q l),?_⟩
  intro p valid eq T P g
  obtain ⟨_,_,b,_⟩ := g.core valid (b:=false) (by simp)
  rw [eq] at b
  cases b with
  | @one z _ _ twin =>
    obtain ⟨s,h⟩ := twin.expand (subset_univ _)
    exact (mem_sdiff.mp (s twin.root)).2 (v z _ _ h)

end Rainbow.Directions
