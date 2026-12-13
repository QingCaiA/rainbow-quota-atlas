import Rainbow.Turn110
import Rainbow.Trees110

open Finset
namespace Rainbow.Directions
open Packing Long
variable {r h k n x L R d : ℕ} {e : Fin k → ℕ} {c : Fin n → Fin n → Fin k}
    {S : Finset (Fin n)} {F : Finset (Fin k)}

noncomputable def fee (r h : ℕ) := 4*price r h*dilate r h

lemma fees (r h : ℕ) : 1 ≤ initial r h ∧ initial r h ≤ price r h ∧ price r h ≤ fee r h := by
  have p := initialPos r h
  have y := levyPos r h
  have z : 1 ≤ dilate r h := show 0 < _ from by unfold dilate aspect space;positivity
  have a : price r h = 2*initial r h := by unfold price initial;ring
  refine ⟨p,by omega,?_⟩
  unfold fee
  exact le_trans (by omega : price r h ≤ 4*price r h) (Nat.le_mul_of_pos_right _ z)

lemma turnSupply (mt : Matches e c) (st : Stock (r+h) d L R n e)
    (pl : 1 ≤ L) (pr : 3 ≤ R)
    (deep : 3*widthAt L R d < (pool c S F h d).card)
    (light : 3*amount L R d 1 < (pool c S F h (d-1)).card)
    (few : F.card < L) (small : 2*F.card*R^2 < L) :
    Turn c (pool c S F h d) (pool c S F h (d-1)) F := by
  let t := widthAt L R d
  let a := amount L R d 1
  have tp : 0 < t := amountPos pl (by omega) _ _
  have eq : a = t*R^2 := by
    unfold a t widthAt amount scale
    rw [mul_assoc,← pow_add]
  have cap : L*ceilingAt L R d = t*a := by
    rw [← (product L R d).1]
    unfold ceilingAt bulk scale peak
    rw [mul_assoc L (R^_),← pow_add,show 4*d+2+4=4*d+6 by omega];ring
  have wide : 3*t ≤ a := by
    rw [eq,mul_comm t]; exact Nat.mul_le_mul_right _ (by nlinarith)
  apply frontier (S:=univ) mt.1 (subset_univ _) (subset_univ _) tp wide deep.le light.le
  · apply (capMass mt st.2.1 F).trans_lt
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le (R^2))
    have p := Nat.mul_lt_mul_of_pos_right small
      (show 0 < ceilingAt L R d by unfold ceilingAt bulk scale;positivity)
    rw [cap,eq] at p
    linarith only [p]
  intro i
  apply (capMass mt st.2.1 _).trans
  rw [← cap]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ((card_insert_le ..).trans few))

def Shared (r h n x : ℕ) (e : Fin k → ℕ) :=
  ∀ c : Fin n → Fin n → Fin k, Matches e c → ∀ d ≤ r, 1 ≤ d →
  ∀ (S : Finset (Fin n)) (F : Finset (Fin k)), fee r h*(n-S.card)*x^d ≤ k →
    fee r h*(F.card+1)*x^(2*d+1) ≤ k →
      (k < fee r h*(pool c S F h d).card*x^d) ∧
      (2 ≤ d → fee r h*F.card*x^(2*d+2) ≤ k →
        Turn c (pool c S F h d) (pool c S F h (d-1)) F)

set_option maxHeartbeats 1300000 in
theorem shared (xp : 1 ≤ x) (large : initial r h*x^(2*r+1) ≤ k)
    (lo : 20*k ≤ n) (hi : n ≤ space r*k*x) :
    ∃ e : Fin k → ℕ, (∑ i,e i) = n.choose 2 ∧
      (∃ c : Fin n → Fin n → Fin k, Matches e c) ∧ Shared r h n x e := by
  obtain ⟨L,R,g⟩ := board xp large hi
  have hk := (Nat.mul_pos (initialPos r h) (pow_pos xp _)).trans_le large
  obtain ⟨e,s,yes,all⟩ := fund g.pl g.pr g.pay lo g.fit
  refine ⟨e,s,yes,?_⟩
  intro c mt d dr pd S F loss bans
  obtain ⟨pl,area,col⟩ := g.rates dr
  obtain ⟨p,a,b⟩ := fees r h
  have pos := p.trans a
  let M := shift L R r d
  have cost : n-S.card ≤ widthAt M R d := by
    have i := (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ b)).trans loss
    rw [mul_assoc] at i
    exact le_of_mul_le_mul_right (le_of_mul_le_mul_left (i.trans area) pos) (by positivity)
  have few : F.card < M := by
    have i := (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ b)).trans bans
    rw [mul_assoc] at i
    exact le_of_mul_le_mul_right (le_of_mul_le_mul_left (i.trans col) pos) (by positivity)
  have deep := supply hk (by omega) pd pl g.pr (by unfold budget;omega)
    (all d dr) mt g.wide cost few
  constructor
  · rw [mul_assoc]
    apply area.trans_lt
    have lt : widthAt M R d < (pool c S F h d).card := by unfold M;omega
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right lt
      (by positivity : 0 < x^d)) pos) (Nat.mul_le_mul_right _ b)
  intro two cheap
  have val : shift L R r (d-1) = M*R^4 := by
    unfold M shift scale
    rw [mul_assoc,← pow_add,show 4*(r-d)+4=4*(r-(d-1)) by omega]
  have eq : widthAt (M*R^4) R (d-1) = amount M R d 1 := by
    unfold widthAt amount scale
    rw [mul_assoc,← pow_add,show 4+(2*(d-1)+2+2*0)=2*d+2+2*1 by omega]
  have stock := all (d-1) (by omega)
  rw [val] at stock
  have pr := g.pr
  have light := supply hk (by omega) (by omega) (Nat.mul_pos pl (pow_pos pr 4)) pr
    (by unfold budget;omega) stock mt g.wide
    (by rw [eq];exact cost.trans (amountLe pr d (Nat.zero_le _)))
    (few.trans_le (Nat.le_mul_of_pos_right _ (by positivity)))
  rw [eq] at light
  have big : 3 ≤ R := by
    have := g.wide
    unfold radius at this
    have t := Nat.mul_pos (Nat.succ_pos (r+h)) (Nat.succ_pos (h+1))
    linarith only [this,t]
  apply turnSupply mt (all d dr) pl big deep light few
  have u : 4*F.card*R^2 ≤ M := by
    apply le_of_mul_le_mul_right _ (show 0 < x^(2*d+1) by positivity)
    apply le_of_mul_le_mul_left _ pos
    rw [mul_assoc (4*F.card)]
    apply le_trans _ col
    apply le_trans _ cheap
    rw [show 2*d+2=2*d+1+1 by omega,pow_succ x (2*d+1)]
    unfold fee
    linarith only [Nat.mul_le_mul_left (4*price r h*F.card*x^(2*d+1)) g.hi]
  change 2*F.card*R^2 < M
  linarith only [pl,u]

end Rainbow.Directions
