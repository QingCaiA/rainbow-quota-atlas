import Rainbow.Residual106
import Rainbow.Network106

/-! The same quota vector serves every depth. The palette witnessing a
large incidence sum may depend on both the realization and the depth. -/
open Finset Filter
namespace Rainbow.Crossing
open Ranks
open Ranks.EvenScale (centres mem_centres enlargeSupply)
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
    {S T : Finset V} {c : V → V → C} {B : Finset C}
    {r x L h j i R W Q b : ℕ}

noncomputable def load (c : V → V → C) (S : Finset V) (B : Finset C) (T : Finset V) :=
  ∑ v ∈ T, (nbr c S B v).card

noncomputable def active (c : V → V → C) (S : Finset V) (B : Finset C) (T : Finset V) (z : ℕ) :=
  T.filter fun v => z < (nbr c S B v).card

lemma charges (_sub : T ⊆ S) (sn : S.card ≤ size r x) (z : ℕ) :
    load c S B T ≤ T.card*z + (active c S B T z).card*size r x := by
  let Y := active c S B T z
  have small : Y ⊆ T := filter_subset _ _
  have one : (∑ v ∈ T \ Y, (nbr c S B v).card) ≤ T.card*z := by
    have a := sum_le_sum (s:=T \ Y) fun v hv =>
      show (nbr c S B v).card ≤ z from le_of_not_gt fun g =>
        (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨(mem_sdiff.mp hv).1,g⟩)
    rw [sum_const,smul_eq_mul] at a
    exact a.trans (Nat.mul_le_mul_right _ (card_le_card sdiff_subset))
  have two : (∑ v ∈ Y, (nbr c S B v).card) ≤ Y.card*size r x := by
    have a := sum_le_sum (s:=Y) fun v _ =>
      show (nbr c S B v).card ≤ size r x from (card_filter_le ..).trans sn
    rwa [sum_const,smul_eq_mul] at a
  unfold load
  rw [← sum_sdiff small]
  exact Nat.add_le_add one two

theorem pressure (hr : 2 ≤ r) (px : 1 ≤ x) (jr : j < r)
    (st : Stock c S r x (labels r (L+6*r) + 2*Q)) :
    ∃ i, j ≤ i ∧ i < r ∧ ∃ B, Caps c S B (quota r x (i+1)) (ceiling r x) ∧
      Q*bulk r x*quota r x (i+1) < load c S B (EvenScale.centres c S (r-j) L) := by
  let T := EvenScale.centres c S (r-j) L
  have sub : T ⊆ S := fun _ e => (mem_centres.mp e).1
  by_contra! bad
  have rich : Inputs c (S \ T) r x (L+6*r) j := by
    intro i ji ir
    obtain ⟨B,cap,lo,_⟩ := st.2.2.2 (i+1) ir
    have K := counted st.1 st.2.2.1 cap px
    refine ⟨B,K.sub sdiff_subset Subset.rfl,?_⟩
    have drop := mass_drop st.1 B (show S \ T ⊆ S from sdiff_subset)
    rw [Finset.sdiff_sdiff_eq_self sub] at drop
    have bd : load c S B T ≤ Q*bulk r x*quota r x (i+1) := bad i ji ir B K
    unfold load at bd
    linarith only [lo,drop,bd]
  obtain ⟨v,hv,g⟩ := survivingRoot hr px jr st.2.1 st.1 rich
  exact (mem_sdiff.mp hv).2 (mem_centres.mpr
    ⟨(mem_sdiff.mp hv).1,enlargeSupply g sdiff_subset⟩)

lemma account (px : 1 ≤ x) (ji : j ≤ i)
    (sn : S.card ≤ size r x) (sub : T ⊆ S)
    (cost : (R*W+R)*bulk r x*quota r x (i+1) < load c S B T)
    (few : T.card ≤ R*bulk r x) :
    R*quota r x j < (active c S B T (W*quota r x (i+1))).card := by
  by_contra! no
  have z := (charges (c:=c) (B:=B) sub sn (W*quota r x (i+1))).trans
    (Nat.add_le_add (Nat.mul_le_mul_right _ few) (Nat.mul_le_mul_right _ no))
  have p : quota r x j*size r x ≤ bulk r x*quota r x (i+1) := by
    unfold quota size bulk
    rw [← pow_add,← pow_add]
    exact Nat.pow_le_pow_right px (by omega)
  linarith only [cost,z,Nat.mul_le_mul_left R p]

def Flexible (c : V → V → C) (S T : Finset V) (r x j h R : ℕ) :=
  R*bulk r x < T.card ∨
  ∃ Y ⊆ T, R*quota r x j < Y.card ∧
    ∀ v ∈ Y, ∀ w ∈ Y, v ≠ w → OpenPair c S h v w

noncomputable def factor (h R : ℕ) := R*price h+R

theorem alternative (hr : 2 ≤ r) (px : 1 ≤ x) (hh : 3 ≤ h) (jr : j < r)
    (st : Stock c S r x (labels r (L+6*r) + 2*factor h R)) :
    Flexible c S (EvenScale.centres c S (r-j) L) r x j h R := by
  let T := EvenScale.centres c S (r-j) L
  have sub : T ⊆ S := fun _ e => (mem_centres.mp e).1
  by_cases big : R*bulk r x < T.card
  · exact .inl big
  obtain ⟨i,ji,ir,B,K,p⟩ := pressure hr px jr st
  have count := account (W:=price h) px ji st.2.1 sub p (le_of_not_gt big)
  refine .inr ⟨_,filter_subset _ _,count,?_⟩
  intro v hv w hw ne
  exact openings K hh (sub (mem_filter.mp hv).1) (sub (mem_filter.mp hw).1) ne
    (mem_filter.mp hv).2 (mem_filter.mp hw).2

def Package (c : V → V → C) (S : Finset V) (r x L h R : ℕ) :=
  Caps c S ∅ (Substitution.scale r x) ((Substitution.scale r x)^2) ∧
  ∀ j < r, Flexible c S (EvenScale.centres c S (r-j) L) r x j h R

theorem simultaneous (hr : 2 ≤ r) (hh : 3 ≤ h) (L R : ℕ) :
    ∃ D : ℕ, 0 < D ∧ ∀ᶠ k : ℕ in atTop, ∃ x : ℕ, 1 ≤ x ∧
      (k:ℝ)^(1+1/(2*(r:ℝ)+1))/D ≤ (size r x:ℝ) ∧
      ∃ e : Fin k → ℕ, (∑ i, e i) = (size r x).choose 2 ∧
        (∃ c : Fin (size r x) → Fin (size r x) → Fin k, Matches e c) ∧
        ∀ c : Fin (size r x) → Fin (size r x) → Fin k, Matches e c →
          Package c univ r x L h R := by
  let M := labels r (L+6*r) + 2*factor h R
  obtain ⟨D,d,ev⟩ := stocks r M 0 hr ((labels_pos ..).trans (Nat.le_add_right ..))
  refine ⟨D,d,?_⟩
  filter_upwards [ev] with k e
  obtain ⟨x,px,lo,f,sum,can,all⟩ := e
  refine ⟨x,px,lo,f,sum,can,?_⟩
  intro c p
  have st : Stock c univ r x M := by
    simpa only [sdiff_empty] using all c p.1 p.2 ∅ (by simp)
  exact ⟨(Substitution.simultaneous (R:=factor h R) hr px st).1,
    fun _ jr => alternative hr px hh jr st⟩

end Rainbow.Crossing
