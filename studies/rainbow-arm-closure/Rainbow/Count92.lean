import Rainbow.Bridge92
import Rainbow.Extra92
import Rainbow.AnchorPorts92

open Finset Filter
namespace Rainbow.Ranks
open Long (Run Supply Clear Gate)
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T X Y Z : Finset V} {B D F P Q : Finset C} {c : V → V → C}
  {v w z : V} {b A h a t r i j s d L k n m x M : ℕ}

/-- The common row cutoff must make the union of all expensive row sets
small compared with the number of labels in the anchor palette. -/
noncomputable def cutoff (r h : ℕ) :=
  4*r*price h (r+1) + width h + 1

noncomputable def many (r h : ℕ) :=
  (r+1)*(2*width h) + h + 5

noncomputable def labels (r h : ℕ) :=
  cost (2*h) (r+1) * (4*cutoff r h) + 2*many r h + 2*price h (r+1) + 1

lemma labels_pos (r h : ℕ) : 1 ≤ labels r h := by unfold labels;omega

noncomputable def rows (c : V → V → C) (S : Finset V) (B : Finset C) (r x h : ℕ) :=
  S.filter fun v => 4*cutoff r h*bulk r x < (nbr c S B v).card

lemma inflated (H : Caps c S B b A) (le : b ≤ d) : Caps c S B d A :=
  ⟨H.sym,H.pos.trans le,H.sq.trans (Nat.pow_le_pow_left le _),H.all,
    fun i hi => (H.small i hi).trans (Nat.mul_le_mul_left _ le)⟩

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
theorem crowd (_hr : 2 ≤ r) (px : 1 ≤ x) (hp : 1 ≤ h) (hi : i < r)
    (sn : S.card ≤ size r x)
    (K : Caps c S B (quota r x (i+1)) (ceiling r x))
    (massive : labels r h * bulk r x * quota r x (i+1) ≤ mass c S B)
    (o : Board c S (r+1) L a) (ah : a ≤ h) :
    many r h*quota r x i ≤ (rows c S B r x h).card := by
  have pp (i j : ℕ) (ij : i ≤ j) : x^i ≤ x^j := Nat.pow_le_pow_right px ij
  obtain ⟨f,sz,gt⟩ := o.lists
  have z := leftover (d:=bulk r x) (t:=bulk r x) (h:=h) K gt (fun v _ => o.lt v)
    (fun v => (sz v).trans (by omega)) hp (qle px hi)
    (show 0 < bulk r x by unfold bulk;positivity)
    (by apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ sn))
        unfold size bulk ceiling quota;simp only [← pow_add,← pow_mul];apply pp;omega)
    (by unfold ceiling bulk quota;simp only [← pow_add];apply pp;omega)
    (by refine ⟨x^(3*r+3+i),?_,?_,?_⟩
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

/-- Only rows that can spoil the reflection bound are put in T. -/
theorem thinUnion {B : ℕ → Finset C} (px : 1 ≤ x)
    (mu : ∀ i < r, mass c S (B i) ≤ 2*(M*bulk r x*quota r x (i+1))) :
    ∃ T ⊆ S, 2*price h (r+1)*T.card ≤ M*bulk r x ∧
      ∀ i < r, ∀ y ∈ S, y ∉ T → (nbr c S (B i) y).card ≤ cutoff r h*bulk r x := by
  let X := fun i => S.filter fun v => cutoff r h*bulk r x < (nbr c S (B i) v).card
  let T := (range r).biUnion X
  refine ⟨T,biUnion_subset.mpr (fun _ _ => filter_subset _ _),?_,?_⟩
  · have scale : T.card * (cutoff r h*bulk r x) ≤ r*(2*(M*bulk r x*bulk r x)) := by
      apply le_trans (Nat.mul_le_mul_right _ (card_biUnion_le : T.card ≤ ∑ i ∈ range r, (X i).card))
      rw [sum_mul,show r*(2*(M*bulk r x*bulk r x)) = ∑ _i ∈ range r, 2*(M*bulk r x*bulk r x) by simp]
      apply sum_le_sum
      intro i hi
      have b := mem_range.mp hi
      apply le_trans _ ((mu i b).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (qle px b))))
      rw [mass_rows,show (X i).card * (cutoff r h*bulk r x) = ∑ _v ∈ X i, cutoff r h*bulk r x by simp]
      exact (sum_le_sum (s:=X i) fun _ e => (mem_filter.mp e).2.le).trans
        (sum_le_sum_of_subset (filter_subset _ _))
    have pos : 0 < bulk r x := by unfold bulk;positivity
    apply Nat.le_of_mul_le_mul_right _ pos
    apply le_of_not_gt
    intro big
    have l := Nat.mul_le_mul_left (2*r) big.le
    unfold cutoff at scale
    linarith only [scale,l,Nat.zero_le (T.card*width h*bulk r x),
      Nat.mul_pos (show 0 < T.card by
        by_contra! a;rw [Nat.eq_zero_of_le_zero a] at big;simp at big) pos]
  intro i hi y hy out
  exact le_of_not_gt (fun z => out (mem_biUnion.mpr ⟨i,mem_range.mpr hi,mem_filter.mpr ⟨hy,z⟩⟩))

end Rainbow.Ranks
