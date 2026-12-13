import Rainbow.Reservoir
import Rainbow.WindowLaw
import Rainbow.Concentration

open Finset
namespace Rainbow.Packing
open Long
variable {r d k n x R L : ℕ}

noncomputable def fee (r : ℕ) := 2*((r+1)*(coefficient r+6))
noncomputable def space (r : ℕ) := 8*r+20
noncomputable def ratio (r : ℕ) := 2*fee r*space r
noncomputable def stretchBy (r : ℕ) := 4*ratio r
noncomputable def startCost (r : ℕ) := fee r*stretchBy r^(2*r+1)
noncomputable def charge (r : ℕ) := 2*fee r*stretchBy r^(2*r+1)
noncomputable def shift (L R r d : ℕ) := scale L R (4*(r-d))

lemma feePos (r : ℕ) : 4 ≤ fee r := by
  unfold fee
  linarith only [Nat.zero_le (r*coefficient r),Nat.zero_le (coefficient r),Nat.zero_le r]

lemma costPos (r : ℕ) : 1 ≤ startCost r := by
  have := feePos r
  unfold startCost stretchBy ratio space
  exact show 0 < _ from by positivity

lemma reindex (dr : d ≤ r) (L R : ℕ) :
    bulk (shift L R r d) R d = bulk L R r ∧
    scale (shift L R r d) R (4*d+4) = scale L R (4*r+4) ∧
    ∀ i, amount (shift L R r d) R d i = amount L R r (r-d+i) := by
  unfold bulk amount shift scale
  simp only [mul_assoc,← pow_add,show 4*(r-d)+(4*d+2)=4*r+2 by omega,
    show 4*(r-d)+(4*d+4)=4*r+4 by omega]
  refine ⟨trivial,trivial,?_⟩
  intro i
  rw [show 4*(r-d)+(2*d+2+2*i)=2*r+2+2*(r-d+i) by omega]

lemma whole (pl : 1 ≤ L) (pr : 1 ≤ R)
    (pay : fee r*bulk L R r ≤ k) (lo : 20*k ≤ n) (fit : n ≤ scale L R (4*r+4)) :
    ∃ e : Fin k → ℕ, (∑ i,e i) = n.choose 2 ∧
      (∃ c : Fin n → Fin n → Fin k, Matches e c) ∧
      ∀ d ≤ r, Stock r d (shift L R r d) R n e := by
  let D := bulk L R r
  let M := (coefficient r+6)*D
  have dp : 0 < D := by unfold D bulk scale;positivity
  have hk : 4*D ≤ k := (Nat.mul_le_mul_right _ (feePos _)).trans pay
  have enough : 2*((r+1)*M) ≤ k := by
    unfold M D
    simpa only [fee,mul_assoc] using pay
  have small (i : ℕ) (hi : i < r+1) : amount L R r i ≤ k :=
    ((amountLe pr r (show i ≤ r by omega)).trans_eq (amountLast L R r)).trans
      (show D ≤ k by omega)
  have eq : scale L R (4*r+4)^2 = D*ceilingAt L R r := by
    have v : scale L R (4*r+4) = D*R^2 := by unfold D bulk scale;rw [mul_assoc,← pow_add]
    rw [v,mul_pow,← pow_mul]
    change D^2*R^4 = D*(D*R^4)
    ring
  have room : 3*n^2 < k*ceilingAt L R r := by
    apply (Nat.mul_le_mul_left 3 ((Nat.pow_le_pow_left fit 2).trans_eq eq)).trans_lt
    rw [← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by unfold ceilingAt bulk scale;positivity)
  obtain ⟨e,B,sum,_,cap,groups⟩ := finance (amount L R r) (p:=k) (by omega) le_rfl lo enough small room
  refine ⟨e,sum,any_budget (by omega) e sum,?_⟩
  intro d dr
  obtain ⟨a,b,g⟩ := reindex dr L R
  refine ⟨by rwa [b],by unfold ceilingAt;rw [a];exact cap,?_⟩
  intro i hi _
  rw [a,g]
  exact ⟨B _,groups (r-d+i) (by omega)⟩

structure Grid (r k n x L R : ℕ) : Prop where
  pl : 1 ≤ L
  pr : 1 ≤ R
  hi : R^2 ≤ stretchBy r*x
  pay : fee r*bulk L R r ≤ k
  price : k ≤ 2*fee r*bulk L R r
  fit : n ≤ scale L R (4*r+4)

theorem grid (xp : 1 ≤ x) (large : startCost r*x^(2*r+1) ≤ k) (fit : n ≤ space r*k*x) :
    ∃ L R, Grid r k n x L R := by
  have fp := feePos r
  have rp : 0 < ratio r := by unfold ratio space;positivity
  obtain ⟨R,pr,lo,hi⟩ := squareAbove _ (Nat.mul_pos rp xp)
  rw [← mul_assoc] at hi
  change R^2 ≤ stretchBy r*x at hi
  let W := fee r*R^(4*r+2)
  have wp : 0 < W := by unfold W;positivity
  have wk : W ≤ k := by
    apply le_trans _ large
    unfold startCost W
    rw [mul_assoc,← mul_pow,show 4*r+2=2*(2*r+1) by omega,pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hi _)
  let L := k/W
  have pl : 1 ≤ L := (Nat.le_div_iff_mul_le wp).mpr (by simpa)
  have eq : L*W = fee r*bulk L R r := by unfold W bulk scale;ring
  have pay : fee r*bulk L R r ≤ k := eq ▸ Nat.div_mul_le_self k W
  have bound : k ≤ 2*fee r*bulk L R r := by
    have m := Nat.mod_add_div k W
    have b := Nat.mod_lt k wp
    have u := Nat.le_mul_of_pos_left W pl
    change k%W+W*L=k at m
    linarith only [m,b,u,eq]
  refine ⟨L,R,pl,pr,hi,pay,bound,?_⟩
  have h : scale L R (4*r+4) = bulk L R r*R^2 := by unfold bulk scale;rw [mul_assoc,← pow_add]
  rw [h]
  apply fit.trans
  unfold ratio at lo
  linarith only [Nat.mul_le_mul_right (space r*x) bound,Nat.mul_le_mul_left (bulk L R r) lo]

lemma Grid.rates (g : Grid r k n x L R) (dr : d ≤ r) :
    1 ≤ shift L R r d ∧
    k ≤ charge r*(widthAt (shift L R r d) R d*x^d) ∧
    k ≤ charge r*(shift L R r d*x^(2*d+1)) := by
  let l := shift L R r d
  have p := g.pl
  have u := g.pr
  have eq := (reindex dr L R).1
  have rate (a y : ℕ) (ha : a ≤ 2*r+1) (size : bulk l R d = y*(R^2)^a) :
      k ≤ charge r*(y*x^a) := by
    have big := g.price
    rw [← eq,size] at big
    have s := feePos r
    have t : 1 ≤ stretchBy r := show 0 < _ from by unfold stretchBy ratio space;positivity
    have b := Nat.pow_le_pow_left g.hi a
    rw [mul_pow] at b
    have w := b.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right t ha))
    unfold charge
    linarith only [big,Nat.mul_le_mul_left (2*fee r*y) w]
  refine ⟨show 0 < _ from by unfold shift scale;positivity,rate d _ (by omega) ?_,
    rate (2*d+1) _ (by omega) ?_⟩
  · unfold bulk widthAt amount scale
    rw [mul_assoc,← pow_mul,← pow_add,show 2*d+2+2*0+2*d=4*d+2 by omega]
  unfold bulk scale
  rw [← pow_mul,show 2*(2*d+1)=4*d+2 by omega]

end Rainbow.Packing
