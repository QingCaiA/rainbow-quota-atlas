import Rainbow.LongCore2

open Finset
namespace Rainbow.Long
open Nested
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T X Y Z : Finset V} {B D F : Finset C} {c : V → V → C}
  {v w y z x : V} {b A d q a t r i j m n L : ℕ}

variable {M R : ℕ}
noncomputable def coefficient (r : ℕ) : ℕ :=
  cost (allowance r) (cutoff (allowance r)) +
  cost (allowance r) (4*cutoff (allowance r)) + 2*need r + 10


noncomputable def scale (L R i : ℕ) := L*R^i
noncomputable def peak (L R r : ℕ) := L^2 * R^(4*r+6)
noncomputable def amount (L R r j : ℕ) := scale L R (2*r+2+2*j)
lemma scaleMono (pr : 1 ≤ R) (e : i ≤ j) : scale L R i ≤ scale L R j :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pr e)

lemma pairEqual {x y : ℕ} (e : i+j = x+y) :
    scale L R i * scale L R j = scale L R x * scale L R y := by
  unfold scale
  rw [mul_mul_mul_comm L _ L,mul_mul_mul_comm L (R^x) L,← pow_add,← pow_add,e]

lemma pairMono {a b i j : ℕ} (pr : 1 ≤ R) (e : i+j ≤ a+b) :
    scale L R i * scale L R j ≤ scale L R a * scale L R b := by
  calc
    _ = L^2*R^(i+j) := by simp only [scale,pow_add];ring
    _ ≤ L^2*R^(a+b) := Nat.mul_le_mul le_rfl (Nat.pow_le_pow_right pr e)
    _ = _ := by simp only [scale,pow_add];ring

lemma oneTwo {a b i : ℕ} (_pl : 1 ≤ L) (pr : 1 ≤ R) (e : i ≤ a+b) :
    (L^2*R^i) ≤ scale L R a * scale L R b := by
  calc
    _ = L^2*R^(i) := rfl
    _ ≤ L^2*R^(a+b) := Nat.mul_le_mul le_rfl (Nat.pow_le_pow_right pr e)
    _ = _ := by simp only [scale,pow_add];ring

lemma pairThree {a b i j o : ℕ} (_pl : 1 ≤ L) (pr : 1 ≤ R) (e : i+j ≤ a+b+o) :
    (L^2*R^i) * scale L R j ≤ scale L R a * (scale L R b * scale L R o) := by
  calc
    _ = L^3*R^(i+j) := by simp only [scale,pow_add];ring
    _ ≤ L^3*R^(a+b+o) := Nat.mul_le_mul le_rfl (Nat.pow_le_pow_right pr e)
    _ = _ := by simp only [scale,pow_add];ring

lemma threeFour {a b h i j : ℕ} (_pl : 1 ≤ L) (pr : 1 ≤ R) (e : i+j+h ≤ a+b+a+b) :
    scale L R i * (L^2*R^j) * scale L R h ≤ (scale L R a * scale L R b)^2 := by
  calc
    _ = L^4*R^(i+j+h) := by simp only [scale,pow_add];ring
    _ ≤ L^4*R^(a+b+a+b) := Nat.mul_le_mul le_rfl (Nat.pow_le_pow_right pr e)
    _ = _ := by simp only [scale,pow_add];ring

lemma cubeFour {a i j : ℕ} (pl : 1 ≤ L) (pr : 1 ≤ R) (e : i+i+j ≤ a+a+a+a) :
    scale L R i ^ 2 * scale L R j ≤ scale L R a ^ 4 := by
  calc
    _ = L^3*R^(i+i+j) := by simp only [scale,pow_add];ring
    _ ≤ L^4*R^(a+a+a+a) := Nat.mul_le_mul (Nat.pow_le_pow_right pl (by decide)) (Nat.pow_le_pow_right pr e)
    _ = _ := by simp only [scale,pow_add];ring
lemma raiseCap (K : Caps c S D d A) (db : d ≤ b) : Caps c S D b A :=
  ⟨K.sym,K.pos.trans db,K.sq.trans (Nat.pow_le_pow_left db 2),K.all,
    fun i hi => (K.small i hi).trans (Nat.mul_le_mul_left _ db)⟩

lemma cutpos (q : ℕ) : 1 ≤ cutoff q := by
  unfold cutoff block
  exact show 0 < _ from by positivity


lemma amountPos (pl : 1 ≤ L) (h : 1 ≤ R) (r j : ℕ) : 0 < amount L R r j := by
  unfold amount scale
  positivity

lemma amountLe (h : 1 ≤ R) (r : ℕ) (e : i ≤ j) : amount L R r i ≤ amount L R r j :=
  scaleMono h (by omega)

lemma amountLast (L R r : ℕ) : amount L R r r = scale L R (4*r+2) := by
  unfold amount
  rw [show 2*r+2+2*r=4*r+2 by omega]

lemma unionSmall (B : ℕ → Finset C) (bp : 0 < b)
    (mu : ∀ j < r, mass c S (B j) ≤ 2*(M*b)) :
    4*((range r).biUnion (fun j => high c S (B j) (cutoff (allowance r)*b))).card *
      allowance r ≤ M := by
  let q := allowance r
  let L := cutoff q
  let W := fun j => high c S (B j) (L*b)
  have lp : 0 < L := cutpos q
  have low : 8*r*q ≤ L := by
    have rq : r ≤ q := by unfold q allowance;omega
    unfold L cutoff block
    linarith only [Nat.mul_le_mul_right q rq,Nat.zero_le q,Nat.zero_le (q^2)]
  have u : ((range r).biUnion W).card ≤ r*(2*M/L) := by
    apply (card_biUnion_le_card_mul _ W (2*M/L) ?_).trans (by rw [card_range])
    intro j hj
    apply (Nat.le_div_iff_mul_le lp).mpr
    apply le_of_mul_le_mul_right _ bp
    rw [mul_assoc,mul_assoc]
    exact (tallCost c S (B j) (L*b)).trans (mu j (mem_range.mp hj))
  apply le_of_mul_le_mul_right _ lp
  change 4*((range r).biUnion W).card*q*L ≤ M*L
  linarith only [Nat.mul_le_mul_right (q*L) u,Nat.mul_le_mul_left (r*q) (Nat.div_mul_le_self (2*M) L),
    Nat.mul_le_mul_left M low]

variable {ρ : V → ℕ} {f : V → Finset C}

lemma bigRows (pl : 1 ≤ L) (pr : 1 ≤ R) (hj : j < r)
    (H : Caps c S B (amount L R r (j+1)) ((peak L R r))) (sn : S.card ≤ (scale L R (4*r+4)))
    (gate : Gate c S ρ f) (rk : ∀ v ∈ S, ρ v < allowance r) (fs : ∀ v, (f v).card ≤ allowance r)
    (mu : 2*(coefficient r*(scale L R (4*r+2))*amount L R r (j+1)) ≤ mass c S B) :
    need r*amount L R r j ≤
      (high c S B (4*cutoff (allowance r)*(scale L R (4*r+2)))).card := by
  have pp := fun (u v : ℕ) (e : u ≤ v) => scaleMono (L:=L) pr e
  have bd := (amountLe (L:=L) pr r (show j+1 ≤ r by omega)).trans_eq (amountLast L R r)
  apply crowd H gate rk fs bd (t:=(scale L R (4*r+2))) (by unfold scale;positivity)
  · apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ sn)).trans
    apply threeFour pl pr;omega
  · apply pairThree pl pr;omega
  · refine ⟨(scale L R (3*r+3+j)),?_,?_,?_⟩
    · unfold amount;apply pp;omega
    · rw [pow_two];apply pairMono pr;omega
    apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left sn 2)).trans
    apply cubeFour pl pr;omega
  · have := cutpos (allowance r);omega
  have eq : amount L R r j * (scale L R (4*r+4)) = (scale L R (4*r+2)) * amount L R r (j+1) := by
    apply pairEqual;omega
  have w := Nat.mul_le_mul_left (need r*amount L R r j) sn
  rw [mul_assoc, mul_assoc, eq] at w
  apply lt_of_lt_of_le _ mu
  have le : cost (allowance r) (4*cutoff (allowance r)) + 2*need r < 2*coefficient r := by
    unfold coefficient;omega
  linarith only [w,Nat.mul_lt_mul_of_pos_right le
    (Nat.mul_pos (by unfold scale;positivity : 0 < (scale L R (4*r+2))) (amountPos pl pr r (j+1)))]

end Rainbow.Long
