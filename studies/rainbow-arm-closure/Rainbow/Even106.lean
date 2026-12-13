import Rainbow.Abundance96
import Rainbow.Transport106

/-! Separate the lower mass requirement from the original upper one.
The rank and team steps are adapted from Abundance96. -/
open Finset Filter
namespace Rainbow.Ranks.EvenScale
open Long (Supply)
open Rainbow.Crossing (transport Pool weight)
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S : Finset V} {c : V → V → C} {r i h m R L M x : ℕ}

def Reserve (c : V → V → C) (S : Finset V) (r x M : ℕ) :=
  (∀ u v, c u v = c v u) ∧ S.card ≤ size r x ∧
  (∀ i, mass c S {i} ≤ 2*ceiling r x) ∧
  ∀ i < r, ∃ B : Finset C, (∀ j ∈ B, mass c S {j} ≤ 2*quota r x (i+1)) ∧
    M*bulk r x*quota r x (i+1) ≤ mass c S B

lemma teamAt (hr : 1 ≤ r) (px : 1 ≤ x) (hp : 1 ≤ h) (hi : i < r)
    (st : Reserve c S r x M) (rich : labels r h ≤ M)
    (o : Board c S r L h) :
    ∃ j X, Group c S r x h i X ∧ (∀ v ∈ X, o.rank v = j) ∧ 1 ≤ j ∧ j < r := by
  obtain ⟨B,cap,lo⟩ := st.2.2.2 i hi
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
theorem selected (hr : 1 ≤ r) (px : 1 ≤ x) (st : Reserve c S r x M)
    (rich : labels r (L+6*r) ≤ M) : ∃ v ∈ S, Supply c S v r L := by
  classical
  by_contra! no
  obtain ⟨o⟩ := makeBoard hr (L:=L) (h:=L+6*r) le_rfl (fun v g => no v (supplied g) g)
  have hp : 1 ≤ L+6*r := by omega
  choose! f A group eq pos lt using fun i hi => teamAt hr px hp (i:=i) hi st rich o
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


noncomputable def needed (r m L R : ℕ) := labels r (L+6+6*r)+2*weight m L R

theorem pool (hr : 1 ≤ r) (px : 1 ≤ x) (hm : 3 ≤ m)
    (st : Stock c S r x (needed r m L R)) :
    Pool c S (centres c S r L) m (R*quota r x 0) := by
  let T := centres c S r (L+6)
  have ts : T ⊆ S := fun _ h => (mem_centres.mp h).1
  by_contra fail
  have rich : Reserve c (S \ T) r x (labels r (L+6+6*r)) := by
    refine ⟨st.1,(card_le_card sdiff_subset).trans st.2.1,fun i =>
      (mass_mono sdiff_subset Subset.rfl).trans (st.2.2.1 i),?_⟩
    intro i ir
    obtain ⟨B,cap,lo,_⟩ := st.2.2.2 i ir
    have H := counted st.1 st.2.2.1 cap px
    refine ⟨B,fun j hj => (mass_mono sdiff_subset Subset.rfl).trans (cap j hj),?_⟩
    have drop := mass_drop st.1 B (show S \ T ⊆ S from sdiff_subset)
    rw [Finset.sdiff_sdiff_eq_self ts] at drop
    have bd : (∑ v ∈ T, (nbr c S B v).card) ≤ weight m L R*bulk r x*quota r x (i+1) := by
      by_contra! big
      have tu : T ⊆ centres c S r L := fun _ e => mem_centres.mpr
        ⟨ts e,reduceBudget (mem_centres.mp e).2 (by omega)⟩
      apply fail
      refine transport H hr hm ts tu (fun _ e => (mem_centres.mp e).1) (fun _ e => (mem_centres.mp e).2)
        (fun _ a b => mem_centres.mpr ⟨a,b⟩) (qle px ir) ?_ ?_ ?_ big
      · unfold quota bulk;apply Nat.pow_le_pow_right px;omega
      · apply (Nat.mul_le_mul_right _ st.2.1).trans
        unfold size ceiling bulk quota
        simp only [← pow_add];apply Nat.pow_le_pow_right px;omega
      · apply (Nat.mul_le_mul_left _ st.2.1).trans
        unfold size bulk quota
        simp only [← pow_add];apply Nat.pow_le_pow_right px;omega
    unfold needed at lo
    linarith only [lo,drop,bd]
  obtain ⟨v,hv,g⟩ := selected hr px rich (L:=L+6) le_rfl
  exact (mem_sdiff.mp hv).2 (mem_centres.mpr
    ⟨(mem_sdiff.mp hv).1,enlargeSupply g sdiff_subset⟩)

theorem fiveVector (hr : 1 ≤ r) (hm : 3 ≤ m) (L R : ℕ) :
    ∃ D : ℕ, 0 < D ∧ ∀ᶠ k : ℕ in atTop, ∃ n : ℕ, (k:ℝ)^(1+1/(2*(r:ℝ)+2))/D ≤ n ∧
      ∃ e : Fin k → ℕ, (∑ i,e i) = n.choose 2 ∧
        (∃ c : Fin n → Fin n → Fin k, Matches e c) ∧
        ∀ c : Fin n → Fin n → Fin k, Matches e c →
          ∃ b : ℕ, Caps c univ ∅ b (b^2) ∧ Pool c univ (centres c univ r L) m (R*b) := by
  obtain ⟨D,p,ex⟩ := stocks r (needed r m L R) 0 (by simp)
  refine ⟨D,p,?_⟩
  filter_upwards [ex] with k step
  obtain ⟨x,hx,b,e,sum,can,all⟩ := step
  refine ⟨size r x,b,e,sum,can,?_⟩
  intro c a
  have st : Stock c univ r x (needed r m L R) := by
    simpa only [sdiff_empty] using all c a.1 a.2 ∅ (by simp)
  have cap := st.2.2.1
  rw [square] at cap
  exact ⟨quota r x 0,⟨a.1,show 0 < quota r x 0 by unfold quota;positivity,le_rfl,cap,by simp⟩,
    pool hr hx hm st⟩

end Rainbow.Ranks.EvenScale
