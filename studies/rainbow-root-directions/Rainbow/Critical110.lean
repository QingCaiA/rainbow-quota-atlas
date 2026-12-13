import Rainbow.Erasure110
import Rainbow.Starts110

open Finset
namespace Rainbow.Directions
open Packing
variable {p : Pattern} {k m n t f s x N : ℕ}

lemma safeOf (g : Works p m k N) (t f : ℕ) : Tail p m k t f N := by
  intro n hn e he
  obtain ⟨c,mt,free⟩ := g n hn e he
  exact ⟨c,mt,univ,∅,by simp,by simp,fun T P a => (free T P a).elim⟩

theorem starts (valid : Valid p) (mp : 1 ≤ m) (hk : 1 ≤ k) (t f : ℕ) :
    IsLeast {b | Tail p m k t f b} (start p m k t f) :=
  minimum (safeOf (existsStart valid mp hk).1 t f)

theorem zero (valid : Valid p) (mp : 1 ≤ m) (hk : 1 ≤ k) :
    start p m k 0 0 = threshold p m k := by
  have g := starts valid mp hk 0 0
  have u := existsStart valid mp hk
  refine le_antisymm (g.2 (safeOf u.1 _ _)) (u.2 ?_)
  intro n hn e he
  obtain ⟨c,mt,S,F,a,b,ok⟩ := g.1 _ hn e he
  have z : S = univ := eq_of_subset_of_card_le (subset_univ _)
    (by rw [card_univ,Fintype.card_fin];omega)
  have w : F = ∅ := card_eq_zero.mp (by omega)
  subst S F
  exact ⟨c,mt,fun T P i => ok T P i (disjoint_empty_right _)⟩

lemma splitScale (valid : Valid p) (sp : 1 ≤ s) (v : unit p*(t+1) ≤ k) (u : unit p*s ≤ k) :
    ∃ x : ℕ, 1 ≤ x ∧ unit p*weight p t s x ≤ k ∧ k < unit p*weight p t s (2*x) := by
  have pr := valid.1
  obtain ⟨_,_,cp,le,_⟩ := rate p s
  obtain ⟨i,pi,li,hi⟩ := bracket (by omega : 1 ≤ p.r) (Nat.mul_pos cp (Nat.succ_pos _)) v
  obtain ⟨j,pj,lj,hj⟩ := bracket (by omega : 1 ≤ power p s) (Nat.mul_pos cp sp) u
  refine ⟨min i j,by omega,?_,?_⟩
  · unfold weight
    rw [mul_max_of_nonneg _ _ (Nat.zero_le _),← mul_assoc,← mul_assoc]
    exact max_le ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (min_le_left ..) _)).trans li)
      ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (min_le_right ..) _)).trans lj)
  unfold weight
  rw [mul_max_of_nonneg _ _ (Nat.zero_le _),← mul_assoc,← mul_assoc]
  rcases le_total i j with h|h
  · rw [min_eq_left h];exact hi.trans_le (le_max_left ..)
  rw [min_eq_right h];exact hj.trans_le (le_max_right ..)

set_option maxHeartbeats 1300000 in
lemma affordable (valid : Valid p) (mp : 1 ≤ m) (xp : 1 ≤ x)
    (large : dilation p^(2*p.r) ≤ k)
    (lo : unit p*weight p t (m+f) x ≤ k) (hi : k < unit p*weight p t (m+f) (2*x)) :
    Tail p m k t f (multiplier p*k*x) := by
  let s := m+f
  let a := power p s
  let y := dilation p*x
  have sp : 1 ≤ s := by unfold s;omega
  obtain ⟨_,_,cp,le,_⟩ := rate p s
  have pr := valid.1
  have z : 1 ≤ 2*unit p := by omega
  have yp : 0 < y := by unfold y dilation;positivity
  have cost : unit p*(s*x^a) ≤ k := (Nat.mul_le_mul_left _ (le_max_right ..)).trans lo
  have fit : y^p.r ≤ k := by
    have small : x^(2*p.r) ≤ k := (Nat.pow_le_pow_right xp (by unfold a;omega : 2*p.r ≤ a)).trans
      ((Nat.le_mul_of_pos_left _ sp).trans ((Nat.le_mul_of_pos_left _ cp).trans cost))
    have q : (y^p.r)^2 ≤ k^2 := by
      rw [← pow_mul,mul_comm p.r 2,show y=dilation p*x from rfl,mul_pow,pow_two k]
      exact Nat.mul_le_mul large small
    exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _) q
  rw [show multiplier p*k*x = (8*p.r+12)*k*y by unfold multiplier y;ring]
  have eq : y = 2*unit p*(2*x) := by unfold y dilation;ring
  have useColour (high : k < unit p*(s*(2*x)^a)) : k ≤ max 1 (s-1)*y^a := by
    have u : 2*unit p ≤ (2*unit p)^a := by
      simpa only [pow_one] using Nat.pow_le_pow_right z (show 1 ≤ power p s by omega)
    have v : unit p*s ≤ max 1 (s-1)*(2*unit p)^a := by
      apply le_trans _ (Nat.mul_le_mul_left _ u)
      linarith only [Nat.mul_le_mul_left (unit p) (by omega : s ≤ max 1 (s-1)*2)]
    apply high.le.trans
    rw [eq,mul_pow (2*unit p) (2*x),← mul_assoc (unit p),← mul_assoc (max 1 (s-1))]
    exact Nat.mul_le_mul_right _ v
  change k < unit p*max ((t+1)*(2*x)^p.r) (s*(2*x)^a) at hi
  by_cases turn : (t+1)*(2*x)^p.r ≤ s*(2*x)^a
  · rw [max_eq_right turn] at hi
    exact colours valid mp yp fit (useColour hi)
  rw [max_eq_left (lt_of_not_ge turn).le] at hi
  have pt : 1 ≤ t := by
    by_contra! low
    apply turn
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by unfold a;omega))
  have u : 4*unit p ≤ (2*unit p)^p.r := by
    apply le_trans _ (Nat.pow_le_pow_right z pr)
    rw [pow_two]
    linarith only [Nat.le_mul_of_pos_right (unit p) cp]
  have v : 2*unit p*(t+1) ≤ t*(2*unit p)^p.r := by
    apply le_trans _ (Nat.mul_le_mul_left t u)
    linarith only [Nat.mul_le_mul_left (unit p) pt]
  apply vertices valid mp yp fit
  apply (Nat.mul_le_mul_left 2 hi.le).trans
  rw [eq,mul_pow (2*unit p) (2*x)]
  linarith only [Nat.mul_le_mul_right ((2*x)^p.r) v]

theorem critical (valid : Valid p) (mp : 1 ≤ m)
    (large : dilation p^(2*p.r) ≤ k) (v : unit p*(t+1) ≤ k) (u : unit p*(m+f) ≤ k) :
    let g := start p m k t f
    IsLeast {N | Tail p m k t f N} g ∧
    ∃ x : ℕ, 1 ≤ x ∧ unit p*weight p t (m+f) x ≤ k ∧
      k < unit p*weight p t (m+f) (2*x) ∧ 20*k*x < g ∧ g ≤ multiplier p*k*x := by
  obtain ⟨x,xp,lo,hi⟩ := splitScale valid (by omega : 1 ≤ m+f) v u
  have bound := affordable valid mp xp large lo hi
  have leastG := minimum bound
  refine ⟨leastG,x,xp,lo,hi,?_,leastG.2 bound⟩
  by_contra! no
  exact defeats valid mp xp lo (Nat.le_mul_of_pos_right (20*k) xp)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right k (by unfold space;omega))) (leastG.1 _ no)

end Rainbow.Directions
