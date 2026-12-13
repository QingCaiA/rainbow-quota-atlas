import Rainbow.Payment

open Finset
namespace Rainbow.Packing
open Long
variable {n k r d x L R t m : ℕ} {link : Bool}
  {e : Fin k → ℕ} {c : Fin n → Fin n → Fin k}

noncomputable def rate (r : ℕ) := charge r*stretchBy r
noncomputable def constant (r : ℕ) := rate r*(12*(r+1))

lemma prices (r : ℕ) : 1 ≤ charge r ∧ charge r ≤ rate r ∧ rate r ≤ constant r ∧
    startCost r ≤ charge r := by
  have p := costPos r
  have q := feePos r
  have z : 1 ≤ stretchBy r := show 0 < _ from by unfold stretchBy ratio space;positivity
  have eq : charge r = 2*startCost r := by unfold charge startCost;ring
  exact ⟨by omega,Nat.le_mul_of_pos_right _ z,Nat.le_mul_of_pos_right _ (by positivity),by omega⟩

lemma Grid.payable (g : Grid r k n x L R) (dr : d ≤ r) (xp : 1 ≤ x)
    (cost : rate r*t*x^exponent link d ≤ k) :
    t*surcharge link R ≤ shift L R r d := by
  obtain ⟨_,_,v⟩ := g.rates dr
  have p := (prices r).1
  apply le_of_mul_le_mul_left _ p
  apply le_of_mul_le_mul_right _ (show 0 < x^(2*d+1) by positivity)
  rw [mul_assoc,mul_assoc (charge r) (shift L R r d)]
  apply le_trans _ v
  apply le_trans _ cost
  cases link with
  | false =>
    change charge r*(t*1*x^(2*d+1)) ≤ rate r*t*x^(2*d+1)
    rw [mul_one,← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (prices r).2.1)
  | true =>
    change charge r*(t*R^2*x^(2*d+1)) ≤ rate r*t*x^(2*d+2)
    rw [show 2*d+2=2*d+1+1 by omega,pow_succ x (2*d+1)]
    unfold rate
    linarith only [Nat.mul_le_mul_left (charge r*t*x^(2*d+1)) g.hi]

def Strong (r n x : ℕ) (e : Fin k → ℕ) :=
  ∀ c : Fin n → Fin n → Fin k, Matches e c → ∀ d ≤ r, 1 ≤ d →
    ∀ (S : Finset (Fin n)) (F : Finset (Fin k)),
      (charge r*(n-S.card)*x^d ≤ k → charge r*(F.card+1)*x^(2*d+1) ≤ k →
        k < charge r*(roots c S F d (9*d+4)).card*x^d) ∧
      (∀ link, charge r*(n-S.card)*x^d ≤ k → rate r*(F.card+1)*x^exponent link d ≤ k →
        ∃ T P, Piece c S d link T P ∧ Disjoint P F) ∧
      ∀ link m, charge r*(n-S.card+12*(d+1)*m)*x^d ≤ k →
        rate r*(F.card+12*(d+1)*m)*x^exponent link d ≤ k →
          ∃ T P, Pack c S d link m T P ∧ Disjoint P F

theorem hard (xp : 1 ≤ x) (large : startCost r*x^(2*r+1) ≤ k)
    (lo : 20*k ≤ n) (hi : n ≤ space r*k*x) :
    ∃ e : Fin k → ℕ, (∑ i,e i) = n.choose 2 ∧
      (∃ c : Fin n → Fin n → Fin k, Matches e c) ∧ Strong r n x e := by
  obtain ⟨L,R,g⟩ := grid xp large hi
  have hk : 1 ≤ k := (Nat.mul_pos (costPos _) (pow_pos xp _)).trans_le large
  obtain ⟨e,s,yes,all⟩ := whole g.pl g.pr g.pay lo g.fit
  refine ⟨e,s,yes,?_⟩
  intro c mt d dr pd S F
  have stock := all d dr
  obtain ⟨pl,area,col⟩ := g.rates dr
  have pos := (prices r).1
  have pay (a) (h : charge r*a*x^d ≤ k) : a ≤ widthAt (shift L R r d) R d := by
    rw [mul_assoc] at h
    exact le_of_mul_le_mul_right (le_of_mul_le_mul_left (h.trans area) pos) (by positivity)
  refine ⟨?_,?_,?_⟩
  · intro v f
    rw [mul_assoc] at f
    have budgetF : F.card < shift L R r d :=
      le_of_mul_le_mul_right (le_of_mul_le_mul_left (f.trans col) pos) (by positivity)
    have a := reservoir hk dr pd pl g.pr (h:=9*d+4) (by unfold budget;omega) stock mt (pay _ v) budgetF
    rw [mul_assoc]
    apply area.trans_lt
    exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)) pos
  · intro link v f
    have t := g.payable dr xp f
    have p : 0 < surcharge link R := by have := g.pr;unfold surcharge;split <;> positivity
    rw [Nat.succ_mul] at t
    exact findPiece hk pd dr pl g.pr stock mt (pay _ v) (by omega)
  intro link t v f
  exact greedy hk pd dr pl g.pr stock mt (pay _ v) (g.payable dr xp f)

lemma Strong.pack (w : Strong r n x e) (mt : Matches e c) (dr : d ≤ r) (pd : 1 ≤ d)
    (xp : 1 ≤ x) (pay : constant r*m*x^exponent link d ≤ k) :
    ∃ T P, Pack c univ d link m T P := by
  have a : rate r*(12*(d+1)*m)*x^exponent link d ≤ k := by
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left (rate r) (show 12*(d+1) ≤ 12*(r+1) by omega)))).trans pay
  have v := (Nat.mul_le_mul (Nat.mul_le_mul_right (12*(d+1)*m) (prices r).2.1)
    (Nat.pow_le_pow_right xp (show d ≤ exponent link d by unfold exponent;split <;> omega))).trans a
  obtain ⟨T,P,g,_⟩ := (w c mt d dr pd univ ∅).2.2 link m (by simpa using v) (by simpa using a)
  exact ⟨T,P,g⟩

theorem window (hr : 2 ≤ r) (xp : 1 ≤ x) (large : constant r*x^(2*r+1) ≤ k)
    (lo : (8*r+12)*k*x ≤ n) (hi : n ≤ space r*k*x) :
    (∃ e : Fin k → ℕ, (∑ i,e i) = n.choose 2 ∧
      (∃ c : Fin n → Fin n → Fin k, Matches e c) ∧ Strong r n x e) ∧
    (∀ e : Fin k → ℕ, (∑ i,e i) = n.choose 2 →
      ∃ c : Fin n → Fin n → Fin k, Matches e c ∧
        ∀ d ≤ r, 1 ≤ d → ∀ h ≥ 1, (roots c univ ∅ d h).card*x^d ≤ 2*k) ∧
    ∀ d ≤ r, 2 ≤ d →
      (k < charge r*deletion (2*d) k n*x^d ∧ deletion (2*d) k n*x^d ≤ 2*k) ∧
      ∀ link m, 1 ≤ m → k ≤ m*x^exponent link d →
        ∀ e : Fin k → ℕ, (∑ i,e i) = n.choose 2 →
          ∃ c : Fin n → Fin n → Fin k, Matches e c ∧ Stops d link m c := by
  obtain ⟨p,a,b,f⟩ := prices r
  have h := ((Nat.mul_le_mul_right _ (f.trans (a.trans b))).trans large)
  have small : x^r ≤ k := (Nat.pow_le_pow_right xp (by omega : r ≤ 2*r+1)).trans
    ((Nat.le_mul_of_pos_left _ (costPos r)).trans h)
  have hk : 1 ≤ k := (pow_pos xp r).trans_le small
  have fit : 20*k ≤ n := (Nat.mul_le_mul_right k (by omega : 20 ≤ 8*r+12)).trans
    ((Nat.le_mul_of_pos_right _ xp).trans lo)
  have H := hard xp h fit hi
  refine ⟨H,upperRoots (by omega) xp small lo,?_⟩
  intro d dr pd
  have dx := (Nat.pow_le_pow_right xp dr).trans small
  have room := (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right k (by omega : 8*d+12 ≤ 8*r+12))).trans lo
  refine ⟨⟨?_,?_⟩,fun _ _ m t => upperCover pd xp dx room m t⟩
  · by_contra! z
    obtain ⟨e,s,_,w⟩ := H
    obtain ⟨c,mt,S,cost,no⟩ := (deletionLeast (2*d) n hk).1 e s
    have q := (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (charge r) cost)).trans z
    have u := (Nat.mul_le_mul b (Nat.pow_le_pow_right xp (by omega : 2*d+1 ≤ 2*r+1))).trans large
    obtain ⟨_,_,g,_⟩ := (w c mt d dr (by omega) S ∅).2.1 false q (by simpa [exponent] using u)
    cases g with
    | one t =>
      obtain ⟨_,_,y⟩ := t.run mt.1
      exact no (copy mt.1 y le_rfl)
  have eq : d-2+2=d := by omega
  have fit' : span r*k*x ≤ n := (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right k
    (show span r ≤ 8*r+12 by unfold span;omega))).trans lo
  simpa only [eq] using clearUpper hk xp (show d-2 ≤ r by omega)
    (by rwa [eq]) fit' (show 2*(d-2)+3 ≤ 2*d by omega)

end Rainbow.Packing
