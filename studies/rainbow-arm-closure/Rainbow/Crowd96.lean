import Rainbow.Teams92
import Rainbow.Scale96

open Finset Filter
namespace Rainbow.Ranks.EvenScale
open Long (Run Supply Clear Gate)
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T X Y Z : Finset V} {B D F P Q : Finset C} {c : V → V → C}
  {v w z : V} {b A h a t r i j s d L k n m x M : ℕ}

noncomputable def rows (c : V → V → C) (S : Finset V) (B : Finset C) (r x h : ℕ) :=
  S.filter fun v => 4*cutoff r h*bulk r x < (nbr c S B v).card

lemma counted (sc : ∀ u v, c u v = c v u)
    (max : ∀ j, mass c S {j} ≤ 2*ceiling r x)
    (bd : ∀ j ∈ B, mass c S {j} ≤ 2*quota r x (i+1))
    (px : 1 ≤ x) :
    Caps c S B (quota r x (i+1)) (ceiling r x) := by
  refine ⟨sc,show 0 < quota r x (i+1) by unfold quota;positivity,?_,max,bd⟩
  unfold quota ceiling;rw [← pow_mul];exact Nat.pow_le_pow_right px (by omega)

lemma qle (px : 1 ≤ x) (hi : i < r) : quota r x (i+1) ≤ bulk r x :=
  Nat.pow_le_pow_right px (by omega)

lemma rowsWide (v : V) (hv : v ∈ rows c S B r x h) :
    width h*bulk r x < (nbr c S B v).card :=
  lt_of_le_of_lt (Nat.mul_le_mul_right _ (by unfold cutoff;omega)) (mem_filter.mp hv).2

set_option maxHeartbeats 1000000 in
theorem crowd (_hr : 1 ≤ r) (px : 1 ≤ x) (hp : 1 ≤ h) (hi : i < r)
    (sn : S.card ≤ size r x)
    (K : Caps c S B (quota r x (i+1)) (ceiling r x))
    (massive : labels r h * bulk r x * quota r x (i+1) ≤ mass c S B)
    (o : Board c S r L a) (ah : a ≤ h) :
    many r h*quota r x i ≤ (rows c S B r x h).card := by
  have pp (i j : ℕ) (ij : i ≤ j) : x^i ≤ x^j := Nat.pow_le_pow_right px ij
  obtain ⟨f,sz,gt⟩ := o.lists
  have z := leftover (d:=bulk r x) (t:=bulk r x) (h:=h) K gt (fun v _ => (o.lt v).trans (Nat.lt_succ_self r))
    (fun v => (sz v).trans (by omega)) hp (qle px hi)
    (show 0 < bulk r x by unfold bulk;positivity)
    (by apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ sn))
        unfold size bulk ceiling quota;simp only [← pow_add,← pow_mul];apply pp;omega)
    (by unfold ceiling bulk quota;simp only [← pow_add];apply pp;omega)
    (by refine ⟨x^(3*r+5+i),?_,?_,?_⟩
        · unfold quota;apply pp;omega
        · unfold bulk quota;rw [← pow_mul,← pow_add];apply pp;omega
        apply le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left sn 2))
        unfold size quota;simp only [← pow_mul,← pow_add];apply pp;omega)
    (show 1 ≤ 4*cutoff r h by unfold cutoff;omega)
  by_contra! small
  let X := rows c S B r x h
  have bnd : (∑ v ∈ X, (nbr c S B v).card) ≤ many r h * (bulk r x * quota r x (i+1)) := by
    have a := sum_le_sum (s:=X) fun v _ => show (nbr c S B v).card ≤ S.card from card_filter_le ..
    rw [sum_const,smul_eq_mul] at a
    apply le_trans (a.trans (Nat.mul_le_mul small.le sn))
    rw [mul_assoc]
    apply Nat.mul_le_mul_left
    unfold quota size bulk;rw [← pow_add,← pow_add];apply pp;omega
  change mass c S B ≤ _ + 2*∑ v ∈ X, (nbr c S B v).card at z
  have pos : 0 < bulk r x*quota r x (i+1) := by unfold bulk quota;positivity
  unfold labels at massive
  linarith only [massive,z,bnd,pos,Nat.zero_le (price h (r+1)*bulk r x*quota r x (i+1))]

def Group (c : V → V → C) (S : Finset V) (r x h i : ℕ) (X : Finset V) :=
  X ⊆ S ∧ 2*(width h*quota r x i) ≤ X.card ∧
  ∃ B, Caps c S B (bulk r x) (ceiling r x) ∧
    (∀ j ∈ B, mass c S {j} ≤ 2*quota r x (i+1)) ∧
    ∀ v ∈ X, width h*bulk r x < (nbr c S B v).card

lemma Group.link (px : 1 ≤ x) (hp : 1 ≤ h) (a : Group c S r x h i X)
    (b : Group c S r x h j Y) (ij : i < j) : Linked c S h X Y := by
  obtain ⟨xs,nx,D,k,tiny,wd⟩ := a
  obtain ⟨ys,ny,B,g,_,wb⟩ := b
  intro A ax E ey sa se U F sz
  by_contra! bad
  have ap : 0 < quota r x (i+1) := by unfold quota;positivity
  have tp : 0 < quota r x i := by unfold quota;positivity
  have ar : ceiling r x ≤ quota r x i*quota r x (i+1) := by
    unfold ceiling quota;rw [← pow_add];exact Nat.pow_le_pow_right px (by omega)
  have bd : ceiling r x ≤ quota r x (i+1)*bulk r x := by
    unfold ceiling quota bulk;rw [← pow_add];exact Nat.pow_le_pow_right px (by omega)
  have le : width h*quota r x (i+1) ≤ width h*quota r x j :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right px (by omega))
  exact paired (U:=U) (F:=F) g k tiny hp ap tp ar bd (ax.trans xs) (ey.trans ys) sz
    (fun v hv w hw a b i p => bad v hv w hw a b i p)
    (fun w hw => wb _ (ey hw)) (fun v hv => wd _ (ax hv)) (by omega) (by omega)


end Rainbow.Ranks.EvenScale
