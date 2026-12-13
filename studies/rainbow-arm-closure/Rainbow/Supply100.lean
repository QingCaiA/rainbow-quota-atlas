import Rainbow.Laws96

/-! One odd-scale budget supplies all depths at once. We drop the initial
palettes, not the terminal ones, when paying for a large deleted set. -/
open Finset Filter
namespace Rainbow.Substitution
open Ranks
open Long (Supply)
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
    {S U : Finset V} {c : V → V → C}
    {r x L h j i R : ℕ}

lemma tail_mass (st : Stock c S r x (labels r h + 2*R)) (px : 1 ≤ x)
    (u : U.card ≤ R*quota r x j) (ji : j ≤ i) (ir : i < r) :
    ∃ B, Caps c (S \ U) B (quota r x (i+1)) (ceiling r x) ∧
      labels r h * bulk r x * quota r x (i+1) ≤ mass c (S \ U) B := by
  obtain ⟨B,cap,lo,_⟩ := st.2.2.2 (i+1) ir
  refine ⟨B,(counted st.1 st.2.2.1 cap px).sub sdiff_subset Subset.rfl,?_⟩
  have loss := mass_drop st.1 B (show S \ U ⊆ S from sdiff_subset)
  have z : S \ (S \ U) ⊆ U := by
    intro v hv
    obtain ⟨p,b⟩ := mem_sdiff.mp hv
    exact of_not_not fun h => b (mem_sdiff.mpr ⟨p,h⟩)
  have rows := sum_le_sum (s:=S \ (S \ U)) fun v _ =>
    show (nbr c S B v).card ≤ size r x from (card_filter_le ..).trans st.2.1
  rw [sum_const,smul_eq_mul] at rows
  have pay : 2 * (R*quota r x j*size r x) ≤ 2*R*bulk r x*quota r x (i+1) := by
    rw [mul_assoc R,← mul_assoc 2 R,mul_assoc (2*R)]
    apply Nat.mul_le_mul_left
    unfold quota size bulk
    rw [← pow_add,← pow_add]
    apply Nat.pow_le_pow_right px
    omega
  have bnd := (Nat.mul_le_mul_left 2
    (rows.trans (Nat.mul_le_mul_right _ ((card_le_card z).trans u)))).trans pay
  rw [add_mul,add_mul] at lo
  omega

lemma population (hr : 2 ≤ r) (px : 1 ≤ x) (hp : 1 ≤ h)
    (st : Stock c S r x (labels r h + 2*R)) (u : U.card ≤ R*quota r x j)
    (o : Board c (S \ U) (r+1) L h) (ji : j ≤ i) (ir : i < r) :
    ∃ m X, Group c (S \ U) r x h i X ∧ (∀ v ∈ X, o.rank v = m) ∧ 1 ≤ m ∧ m ∈ Set.range o.rank := by
  obtain ⟨B,K,lo⟩ := tail_mass st px u ji ir
  have H := inflated K (qle px ir)
  have big := crowd hr px hp ir ((card_le_card sdiff_subset).trans st.2.1) K lo o le_rfl
  let T := rows c (S \ U) B r x h
  let P := fun m => T.filter fun v => o.rank v = m
  have cover : T ⊆ (range (r+1)).biUnion P := fun v hv =>
    mem_biUnion.mpr ⟨_,mem_range.mpr (o.lt v),mem_filter.mpr ⟨hv,rfl⟩⟩
  have pos : 0 < quota r x i := by unfold quota;positivity
  have pick : ∃ m, 2*(width h*quota r x i) ≤ (P m).card := by
    by_contra! no
    have a := (card_le_card cover).trans (card_biUnion_le_card_mul _ _ _ (fun m _ => (no m).le))
    rw [card_range] at a
    change many r h*quota r x i ≤ T.card at big
    unfold many at big
    linarith only [big,a,pos,Nat.zero_le (h*quota r x i)]
  obtain ⟨m,bigm⟩ := pick
  have sub : P m ⊆ T := filter_subset _ _
  have inside : P m ⊆ S \ U := sub.trans (filter_subset _ _)
  have wd (v) (hv : v ∈ P m) := rowsWide v (sub hv)
  have eq (v) (hv : v ∈ P m) := (mem_filter.mp hv).2
  have wp := width_pos h
  obtain ⟨v,hv⟩ := card_pos.mp (lt_of_lt_of_le (by positivity) bigm)
  refine ⟨m,P m,⟨inside,bigm,B,H,K.small,wd⟩,eq,?_,v,eq v hv⟩
  rw [← eq v hv]
  exact o.first v (firm H (inside hv) (wd v hv))

theorem tailRoot (hr : 2 ≤ r) (px : 1 ≤ x) (jr : j < r)
    (st : Stock c S r x (labels r (L+6*r) + 2*R)) (u : U.card ≤ R*quota r x j) :
    ∃ v ∈ S \ U, Supply c (S \ U) v (r-j) L := by
  classical
  by_contra! no
  let h := L+6*r
  have hp : 1 ≤ h := by unfold h;omega
  obtain ⟨b⟩ := makeBoard (show 1 ≤ r-j by omega) (L:=L) (h:=h) (by unfold h;omega)
    (fun v g => no v (supplied g) g)
  let o : Board c (S \ U) (r+1) L h :=
    ⟨b.rank,b.U,b.f,fun v => (b.lt v).trans (by omega),b.sz,b.out,b.first,b.arm,b.block⟩
  choose! f X groups tag pos ran using fun i (a : j ≤ i) (z : i < r) =>
    population hr px hp st u o a z
  let T := Ico j r
  have diff (i) (hi : i ∈ T) (m) (hm : m ∈ T) (lt : i < m) : f i ≠ f m := by
    obtain ⟨l,a⟩ := mem_Ico.mp hi
    obtain ⟨d,p⟩ := mem_Ico.mp hm
    exact ((groups i l a).link px hr hp (groups m d p) lt).diff st.1 o le_rfl (tag i l a) (tag m d p)
  have inj : Set.InjOn f ↑T := by
    intro i a m t e
    rcases lt_trichotomy i m with l|l|l
    · exact (diff _ a _ t l e).elim
    · exact l
    exact (diff _ t _ a l e.symm).elim
  have sub : T.image f ⊆ (range (r-j)).erase 0 := by
    intro m hm
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
    obtain ⟨l,t⟩ := mem_Ico.mp hi
    obtain ⟨v,e⟩ := ran i l t
    exact mem_erase.mpr ⟨Nat.ne_of_gt (pos i l t),mem_range.mpr (e.symm.trans_lt (b.lt v))⟩
  have bound := card_le_card sub
  rw [card_image_of_injOn inj,card_erase_of_mem (mem_range.mpr (by omega)),card_range] at bound
  unfold T at bound
  rw [Nat.card_Ico] at bound
  omega

noncomputable def scale (r x : ℕ) := x^(2*r+3)

def Reservoirs (c : V → V → C) (S : Finset V) (r x L R : ℕ) :=
    Caps c S ∅ (scale r x) ((scale r x)^2) ∧
    ∀ j < r, R*quota r x j < (EvenScale.centres c S (r-j) L).card

theorem simultaneous (hr : 2 ≤ r) (px : 1 ≤ x)
    (st : Stock c S r x (labels r (L+6*r) + 2*R)) :
    Reservoirs c S r x L R := by
  have eq : (scale r x)^2 = ceiling r x := by
    unfold scale ceiling;rw [← pow_mul];congr 1;omega
  refine ⟨⟨st.1,show 0 < scale r x by unfold scale;positivity,le_rfl,by rw [eq];exact st.2.2.1,
    by simp⟩,?_⟩
  intro j jr
  by_contra! small
  obtain ⟨v,hv,g⟩ := tailRoot hr px jr st small
  exact (mem_sdiff.mp hv).2 (EvenScale.mem_centres.mpr
    ⟨(mem_sdiff.mp hv).1,EvenScale.enlargeSupply g sdiff_subset⟩)

theorem supplyVector (hr : 2 ≤ r) (L R : ℕ) :
    ∃ D : ℕ, 0 < D ∧ ∀ᶠ k : ℕ in atTop, ∃ x : ℕ, 1 ≤ x ∧
      (k:ℝ)^(1+1/(2*(r:ℝ)+1))/D ≤ (size r x:ℝ) ∧
      ∃ e : Fin k → ℕ, (∑ i, e i) = (size r x).choose 2 ∧
        (∃ c : Fin (size r x) → Fin (size r x) → Fin k, Matches e c) ∧
        ∀ c : Fin (size r x) → Fin (size r x) → Fin k, Matches e c → Reservoirs c univ r x L R := by
  let M := labels r (L+6*r) + 2*R
  obtain ⟨D,d,ev⟩ := stocks r M 0 hr ((labels_pos ..).trans (Nat.le_add_right ..))
  refine ⟨D,d,?_⟩
  filter_upwards [ev] with k e
  obtain ⟨x,px,lo,f,sum,can,all⟩ := e
  refine ⟨x,px,lo,f,sum,can,?_⟩
  intro c p
  apply simultaneous hr px
  simpa only [sdiff_empty] using all c p.1 p.2 ∅ (by simp)

end Rainbow.Substitution
