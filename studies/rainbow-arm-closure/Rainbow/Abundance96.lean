import Rainbow.Crowd96
import Rainbow.Round96
import Rainbow.Walk92
import Rainbow.Simultaneous

/-! At even denominator we need a large set of robust centres, not one
additional triangle. A square-root deletion budget replaces the anchor. -/

open Finset Filter
namespace Rainbow.Ranks.EvenScale
open Long (Run Supply)
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T X : Finset V} {B : Finset C} {c : V → V → C}
  {v w : V} {h r i j L k n x M R : ℕ}

lemma team (hr : 1 ≤ r) (px : 1 ≤ x) (hp : 1 ≤ h) (hi : i < r)
    (st : Stock c S r x M) (rich : labels r h ≤ M)
    (o : Board c S r L h) :
    ∃ j X, Group c S r x h i X ∧ (∀ v ∈ X, o.rank v = j) ∧ 1 ≤ j ∧ j < r := by
  obtain ⟨B,cap,lo,_⟩ := st.2.2.2 i hi
  have K := counted st.1 st.2.2.1 cap px
  have H := inflated K (qle px hi)
  have big := crowd hr px hp hi st.2.1 K
    ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ rich)).trans lo) o le_rfl
  let T := rows c S B r x h
  let P := fun j => T.filter fun v => o.rank v = j
  have cover : T ⊆ (range r).biUnion P := fun v hv =>
    mem_biUnion.mpr ⟨_,mem_range.mpr (o.lt v),mem_filter.mpr ⟨hv,rfl⟩⟩
  have pos : 0 < quota r x i := by unfold quota;positivity
  have pick : ∃ j, 2*(width h*quota r x i) ≤ (P j).card := by
    by_contra! no
    have a := (card_le_card cover).trans (card_biUnion_le_card_mul _ _ _ (fun j _ => (no j).le))
    rw [card_range] at a
    change many r h*quota r x i ≤ T.card at big
    unfold many at big
    linarith only [big,a,pos,Nat.zero_le (h*quota r x i),Nat.zero_le (width h*quota r x i)]
  obtain ⟨j,bigj⟩ := pick
  have sub : P j ⊆ T := filter_subset _ _
  have inside : P j ⊆ S := sub.trans (filter_subset _ _)
  have wd (v) (hv : v ∈ P j) := rowsWide v (sub hv)
  have eq (v) (hv : v ∈ P j) := (mem_filter.mp hv).2
  have wp := width_pos h
  obtain ⟨v,hv⟩ := card_pos.mp (lt_of_lt_of_le (by positivity) bigj)
  refine ⟨j,P j,⟨inside,bigj,B,H,cap,wd⟩,eq,?_⟩
  rw [← eq v hv]
  exact ⟨o.first v (firm H (inside hv) (wd v hv)),o.lt v⟩

/-- No full occupation of r distinct positive ranks below r. -/
theorem root (hr : 1 ≤ r) (px : 1 ≤ x) (st : Stock c S r x M)
    (rich : labels r (L+6*r) ≤ M) : ∃ v ∈ S, Supply c S v r L := by
  classical
  by_contra! no
  obtain ⟨o⟩ := makeBoard hr (L:=L) (h:=L+6*r) le_rfl (fun v g => no v (supplied g) g)
  have hp : 1 ≤ L+6*r := by omega
  choose! f A group eq pos lt using fun i hi => team hr px hp (i:=i) hi st rich o
  have diff (i) (hi : i < r) (j) (hj : j < r) (ij : i < j) : f i ≠ f j :=
    ((group i hi).link px hp (group j hj) ij).diff st.1 o le_rfl (eq i hi) (eq j hj)
  have inj : Set.InjOn f ↑(range r) := by
    intro i u j v e
    have hi := mem_range.mp u
    have hj := mem_range.mp v
    rcases lt_trichotomy i j with l|l|l
    · exact (diff i hi j hj l e).elim
    · exact l
    exact (diff j hj i hi l e.symm).elim
  have sub : (range r).image f ⊆ (range r).erase 0 := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    have p := pos i (mem_range.mp hi)
    have l := lt i (mem_range.mp hi)
    exact mem_erase.mpr ⟨by omega,mem_range.mpr l⟩
  have := card_le_card sub
  rw [card_image_of_injOn inj,card_erase_of_mem (mem_range.mpr hr),card_range] at this
  omega

lemma enlargeRun {P : Finset C} (p : Run c T n v w X P) (sub : T ⊆ S) :
    Run c S n v w X P := by
  induction p with
  | nil h => exact .nil (sub h)
  | step u b _ e f g ih =>
    exact .step (sub u) ⟨sub b.left,sub b.right,b.vl,b.vr,b.lr,b.spokes,b.first,b.second⟩ ih e f g

lemma enlargeSupply (p : Supply c T v r L) (sub : T ⊆ S) : Supply c S v r L := by
  intro U F a b d
  obtain ⟨w,Y,P,g,u,f⟩ := p U F a b d
  exact ⟨w,Y,P,enlargeRun g sub,u,f⟩

noncomputable def centres (c : V → V → C) (S : Finset V) (r L : ℕ) : Finset V := by
  classical
  exact S.filter fun v => Supply c S v r L

lemma mem_centres : v ∈ centres c S r L ↔ v ∈ S ∧ Supply c S v r L := by
  classical
  exact mem_filter

theorem abundance (hr : 1 ≤ r) (px : 1 ≤ x) (rich : labels r (L+6*r) ≤ M)
    (robust : ∀ U : Finset V, U.card ≤ R*quota r x 0 → Stock c (S \ U) r x M) :
    R*quota r x 0 < (centres c S r L).card := by
  by_contra! few
  obtain ⟨v,hv,g⟩ := root hr px (robust _ few) rich
  exact (mem_sdiff.mp hv).2 (mem_centres.mpr ⟨(mem_sdiff.mp hv).1,enlargeSupply g sdiff_subset⟩)

/-- The same vector forces a large supply of roots in every realization. -/
theorem force (hr : 1 ≤ r) (L R : ℕ) :
    ∃ D : ℕ, 0 < D ∧ ∀ᶠ k : ℕ in atTop, ∃ n : ℕ, (k:ℝ)^(1+1/(2*(r:ℝ)+2))/D ≤ n ∧
      ∃ e : Fin k → ℕ, (∑ i, e i) = n.choose 2 ∧
        (∃ c : Fin n → Fin n → Fin k, Matches e c) ∧
        ∀ c : Fin n → Fin n → Fin k, Matches e c →
          ∃ b : ℕ, Caps c univ ∅ b (b^2) ∧ R*b < (centres c univ r L).card := by
  let M := labels r (L+6*r) + 2*R
  obtain ⟨D,p,ex⟩ := stocks r M R (by unfold M;omega)
  refine ⟨D,p,?_⟩
  filter_upwards [ex] with k step
  obtain ⟨x,hx,b,e,s,can,all⟩ := step
  refine ⟨size r x,b,e,s,can,?_⟩
  rintro c ⟨sc,eq⟩
  have st := all c sc eq
  have cap := (st ∅ (by simp)).2.2.1
  rw [sdiff_empty,square] at cap
  exact ⟨quota r x 0,⟨sc,show 0 < quota r x 0 by unfold quota;positivity,le_rfl,cap,by simp⟩,
    abundance hr hx (by unfold M;omega) st⟩

end Rainbow.Ranks.EvenScale
