import Rainbow.Packing110

/- The integer bracket follows Tail, with an exceptional first component
and a proof of existence at all k, independent of the power estimates. -/
open Finset
namespace Rainbow.Directions
open Long Packing
variable {n k r x N m : ℕ} {p : Pattern}

def Works (p : Pattern) (m k N : ℕ) :=
  ∀ n ≥ N, ∀ e : Fin k → ℕ, (∑ i,e i) = n.choose 2 →
    ∃ c : Fin n → Fin n → Fin k, Matches e c ∧ ∀ T P, ¬Copies c univ p m T P

noncomputable def threshold (p : Pattern) (m k : ℕ) := sInf {N | Works p m k N}

lemma least (h : Works p m k N) : IsLeast {b | Works p m k b} (threshold p m k) :=
  ⟨Nat.sInf_mem ⟨N,h⟩,fun _ b => Nat.sInf_le b⟩

lemma single (valid : Valid p) (xp : 1 ≤ x) (fit : x^p.r ≤ k)
    (tm : 1 ≤ m) (big : k ≤ x^(2*p.r+1)) :
    Works p m k ((8*p.r+12)*k*x) := by
  intro n hn e he
  obtain ⟨c,mt,avoid⟩ := Cascade.deepUpper valid.1 le_rfl xp fit big n hn e he
    ⟨univ,by simp,by simp⟩
  refine ⟨c,mt,?_⟩
  intro T P packed
  cases packed with
  | empty => omega
  | add _ b _ _ =>
    obtain ⟨_,_,part,_⟩ := b.core valid (b:=false) (by simp)
    cases part with
    | one a =>
      obtain ⟨_,_,q⟩ := a.run mt.1
      exact avoid (copy mt.1 q le_rfl).copy

lemma largeOrders (valid : Valid p) (xp : 1 ≤ x) (fit : x^p.r ≤ k)
    (tm : 1 ≤ m) (big : k ≤ max 1 (m-1)*x^power p m) :
    Works p m k ((8*p.r+12)*k*x) := by
  rcases tm.eq_or_lt with e|two
  · subst m
    exact single valid xp fit le_rfl (by simpa [power,Mode,exponent] using big)
  rw [max_eq_right (by omega : 1 ≤ m-1)] at big
  intro n hn e he
  obtain ⟨c,mt,F,sz,all⟩ := upperCover valid.1 xp fit hn (by omega : 1 ≤ m-1)
    (link:=Mode p m) big e he
  refine ⟨c,mt,fun _ _ g => ?_⟩
  have le := (g.hit valid (b:=Mode p m) (by intro h;exact (Bool.and_eq_true _ _ |>.mp h).1) all).trans
    (card_le_card inter_subset_right)
  omega

lemma fails (valid : Valid p) (xp : 1 ≤ x) (mp : 1 ≤ m)
    (small : unit p*m*x^power p m ≤ k) (good : Works p m k N) :
    20*k*x < N := by
  obtain ⟨_,h,_,le,_⟩ := rate p m
  have z := (Nat.mul_le_mul (h.trans (Nat.le_mul_of_pos_right _ mp))
    (Nat.pow_le_pow_right xp le)).trans small
  obtain ⟨e,s,_,w⟩ := shared xp z (Nat.le_mul_of_pos_right (20*k) xp)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right k (by unfold space;omega)))
  by_contra! no
  obtain ⟨c,mt,q⟩ := good _ no e s
  obtain ⟨_,_,g⟩ := batch valid w mt xp small
  exact q _ _ g

noncomputable def dilation (p : Pattern) := 4*unit p
noncomputable def multiplier (p : Pattern) := (8*p.r+12)*dilation p

set_option maxHeartbeats 1100000 in
theorem twoSided (valid : Valid p) (tm : 1 ≤ m)
    (large : dilation p^(2*p.r) ≤ k) (size : unit p*m ≤ k) :
    IsLeast {N | Works p m k N} (threshold p m k) ∧
    ∃ x : ℕ, 1 ≤ x ∧ unit p*m*x^power p m ≤ k ∧
      k < unit p*m*(2*x)^power p m ∧
      20*k*x < threshold p m k ∧ threshold p m k ≤ multiplier p*k*x := by
  let a := power p m
  obtain ⟨_,_,cp,le,_⟩ := rate p m
  have mp : 0 < m := by omega
  have dp : 0 < dilation p := by unfold dilation;positivity
  obtain ⟨x,xp,lo,hi⟩ := bracket (show 1 ≤ power p m by omega) (Nat.mul_pos cp mp) size
  let y := dilation p*x
  have fit : y^p.r ≤ k := by
    have le : x^(2*p.r) ≤ k :=
      (Nat.pow_le_pow_right xp (show 2*p.r ≤ power p m by omega)).trans
        ((Nat.le_mul_of_pos_left _ (Nat.mul_pos cp mp)).trans lo)
    have q : (y^p.r)^2 ≤ k^2 := by
      rw [← pow_mul,mul_comm p.r 2,show y=dilation p*x from rfl,mul_pow,pow_two k]
      exact Nat.mul_le_mul large le
    exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _) q
  have enough : k ≤ max 1 (m-1)*y^a := by
    have z : 1 ≤ 2*unit p := by omega
    have u : 2*unit p ≤ (2*unit p)^a := by
      simpa only [pow_one] using Nat.pow_le_pow_right z (show 1 ≤ power p m by omega)
    have v : unit p*m ≤ max 1 (m-1)*(2*unit p)^a := by
      apply le_trans _ (Nat.mul_le_mul_left _ u)
      linarith only [Nat.mul_le_mul_left (unit p) (by omega : m ≤ max 1 (m-1)*2)]
    apply hi.le.trans
    rw [show y = 2*unit p*(2*x) by unfold y dilation;ring,mul_pow (2*unit p) (2*x),← mul_assoc (max 1 (m-1))]
    exact Nat.mul_le_mul_right _ v
  have q := least (largeOrders valid (by unfold y;positivity : 0 < y) fit tm enough)
  refine ⟨q,x,xp,lo,hi,fails valid xp mp lo q.1,?_⟩
  apply (q.2 (largeOrders valid (by unfold y;positivity : 0 < y) fit tm enough)).trans
  unfold y multiplier
  exact le_of_eq (by ring)

theorem powerLaw (valid : Valid p) (tm : 1 ≤ m)
    (large : dilation p^(2*p.r) ≤ k) (size : unit p*m ≤ k) :
    let a := power p m
    let g := threshold p m k
    IsLeast {N | Works p m k N} g ∧
    k^(a+1) < unit p*m*g^a ∧
    m*g^a ≤ multiplier p^a*k^(a+1) := by
  obtain ⟨q,x,_,lo,hi,u,v⟩ := twoSided valid tm large size
  let a := power p m
  have cp := (rate p m).2.2.1
  have kp : 0 < k := (Nat.mul_pos cp (by omega : 0 < m)).trans_le size
  refine ⟨q,?_,?_⟩
  · rw [pow_succ']
    apply (Nat.mul_lt_mul_of_pos_right hi (pow_pos kp _)).trans_le
    rw [mul_assoc,← mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (by linarith only [u,Nat.zero_le (k*x)] : 2*x*k ≤ threshold p m k) _)
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left v a)).trans
  have h : m*x^a ≤ k := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left m cp)).trans lo
  rw [pow_succ k]
  simp only [mul_pow]
  linarith only [Nat.mul_le_mul_left (multiplier p^a*k^a) h]

end Rainbow.Directions
