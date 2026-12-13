import Rainbow.Joint

open Finset
namespace Rainbow.Packing
variable {r x k t M m N a : ℕ} {link : Bool}

def Works (r : ℕ) (link : Bool) (m k N : ℕ) :=
  ∀ n ≥ N, ∀ e : Fin k → ℕ, (∑ i,e i) = n.choose 2 →
    ∃ c : Fin n → Fin n → Fin k, Matches e c ∧ ∀ T P, ¬Pack c univ r link m T P

noncomputable def threshold (r : ℕ) (link : Bool) (m k : ℕ) :=
  sInf {N | Works r link m k N}

lemma least (h : Works r link m k N) :
    IsLeast {b | Works r link m k b} (threshold r link m k) :=
  ⟨Nat.sInf_mem ⟨N,h⟩,fun _ b => Nat.sInf_le b⟩

lemma largeOrders (hr : 2 ≤ r) (xp : 1 ≤ x) (fit : x^r ≤ k)
    (tm : 2 ≤ m) (big : k ≤ (m-1)*x^exponent link r) :
    Works r link m k ((8*r+12)*k*x) := by
  intro n hn e he
  obtain ⟨c,mt,stop⟩ := upperCover hr xp fit hn (by omega : 1 ≤ m-1) big e he
  refine ⟨c,mt,fun _ _ g => ?_⟩
  have := stop.bound g
  omega

lemma fails (hr : 2 ≤ r) (xp : 1 ≤ x) (mp : 1 ≤ m)
    (small : constant r*m*x^exponent link r ≤ k) (good : Works r link m k N) :
    20*k*x < N := by
  have a := prices r
  have b : startCost r ≤ constant r*m :=
    (a.2.2.2.trans (a.2.1.trans a.2.2.1)).trans (Nat.le_mul_of_pos_right _ mp)
  have z := (Nat.mul_le_mul b (Nat.pow_le_pow_right xp
    (show 2*r+1 ≤ exponent link r by unfold exponent;split <;> omega))).trans small
  obtain ⟨e,s,_,w⟩ := hard xp z (Nat.le_mul_of_pos_right (20*k) xp)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right k (by unfold space;omega)))
  by_contra! no
  obtain ⟨c,mt,q⟩ := good _ no e s
  obtain ⟨_,_,g⟩ := w.pack mt le_rfl (by omega) xp small
  exact q _ _ g

lemma bracket (ha : 1 ≤ a) (mp : 1 ≤ M) (mk : M ≤ k) :
    ∃ x : ℕ, 1 ≤ x ∧ M*x^a ≤ k ∧ k < M*(2*x)^a := by
  have ex : ∃ i, k < M*(i+1)^a := by
    refine ⟨k,(Nat.lt_succ_self k).trans_le ?_⟩
    apply le_trans _ (Nat.le_mul_of_pos_left _ mp)
    simpa only [pow_one] using Nat.pow_le_pow_right (Nat.succ_pos k) ha
  let x := Nat.find ex
  have upper : k < M*(x+1)^a := Nat.find_spec ex
  have xp : 1 ≤ x := by
    by_contra! e
    rw [show x=0 by omega] at upper
    simp at upper
    omega
  have lo := Nat.find_min ex (m:=x-1) (show x-1 < x by omega)
  rw [Nat.sub_add_cancel xp] at lo
  exact ⟨x,xp,le_of_not_gt lo,upper.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) a))⟩

noncomputable def dilation (r : ℕ) := 4*constant r
noncomputable def multiplier (r : ℕ) := (8*r+12)*dilation r

set_option maxHeartbeats 1100000 in
theorem twoSided (hr : 2 ≤ r) (link : Bool) (tm : 2 ≤ m)
    (large : dilation r^(2*r) ≤ k) (size : constant r*m ≤ k) :
    IsLeast {N | Works r link m k N} (threshold r link m k) ∧
    ∃ x : ℕ, 1 ≤ x ∧ constant r*m*x^exponent link r ≤ k ∧
      k < constant r*m*(2*x)^exponent link r ∧
      20*k*x < threshold r link m k ∧ threshold r link m k ≤ multiplier r*k*x := by
  let a := exponent link r
  obtain ⟨p,b,c,_⟩ := prices r
  have cp := (p.trans b).trans c
  have mp : 0 < m := by omega
  have dp : 0 < dilation r := by unfold dilation;positivity
  obtain ⟨x,xp,lo,hi⟩ := bracket (positive link r) (Nat.mul_pos cp mp) size
  let y := dilation r*x
  have fit : y^r ≤ k := by
    have le : x^(2*r) ≤ k :=
      (Nat.pow_le_pow_right xp (show 2*r ≤ exponent link r by unfold exponent;split <;> omega)).trans
        ((Nat.le_mul_of_pos_left _ (Nat.mul_pos cp mp)).trans lo)
    have q : (y^r)^2 ≤ k^2 := by
      rw [← pow_mul,mul_comm r 2,show y=dilation r*x from rfl,mul_pow,pow_two k]
      exact Nat.mul_le_mul large le
    exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _) q
  have enough : k ≤ (m-1)*y^a := by
    have z : 1 ≤ 2*constant r := by omega
    have u : 2*constant r ≤ (2*constant r)^a := by
      simpa only [pow_one] using Nat.pow_le_pow_right z (positive link r)
    have v : constant r*m ≤ (m-1)*(2*constant r)^a := by
      apply le_trans _ (Nat.mul_le_mul_left _ u)
      linarith only [Nat.mul_le_mul_left (constant r) (by omega : m ≤ (m-1)*2)]
    apply hi.le.trans
    rw [show y = 2*constant r*(2*x) by unfold y dilation;ring,mul_pow (2*constant r) (2*x),← mul_assoc (m-1)]
    exact Nat.mul_le_mul_right _ v
  have q := least (largeOrders hr (by unfold y;positivity : 0 < y) fit tm enough)
  refine ⟨q,x,xp,lo,hi,fails hr xp mp lo q.1,?_⟩
  apply (q.2 (largeOrders hr (by unfold y;positivity : 0 < y) fit tm enough)).trans
  unfold y multiplier
  exact le_of_eq (by ring)

theorem powerLaw (hr : 2 ≤ r) (link : Bool) (tm : 2 ≤ m)
    (large : dilation r^(2*r) ≤ k) (size : constant r*m ≤ k) :
    let a := exponent link r
    let g := threshold r link m k
    IsLeast {N | Works r link m k N} g ∧
    k^(a+1) < constant r*m*g^a ∧
    m*g^a ≤ multiplier r^a*k^(a+1) := by
  obtain ⟨q,x,_,lo,hi,u,v⟩ := twoSided hr link tm large size
  let a := exponent link r
  have cp : 1 ≤ constant r := by
    obtain ⟨p,b,c,_⟩ := prices r
    exact (p.trans b).trans c
  have kp : 0 < k := (Nat.mul_pos cp (by omega : 0 < m)).trans_le size
  refine ⟨q,?_,?_⟩
  · rw [pow_succ']
    apply (Nat.mul_lt_mul_of_pos_right hi (pow_pos kp _)).trans_le
    rw [mul_assoc,← mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (by linarith only [u,Nat.zero_le (k*x)] : 2*x*k ≤ threshold r link m k) _)
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left v a)).trans
  have h : m*x^a ≤ k := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left m cp)).trans lo
  rw [pow_succ k]
  simp only [mul_pow]
  linarith only [Nat.mul_le_mul_left (multiplier r^a*k^a) h]

end Rainbow.Packing
