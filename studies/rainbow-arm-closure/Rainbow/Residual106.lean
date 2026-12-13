import Rainbow.Supply100

/-! Suffix of the rank argument under a palette-dependent mass hypothesis.
Adapted from Supply100. No common cardinality bound on the deletion set. -/
open Finset
namespace Rainbow.Crossing
open Ranks
open Long (Supply)
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
    {S U : Finset V} {c : V → V → C}
    {r x L h j i : ℕ}

def Inputs (c : V → V → C) (T : Finset V) (r x h j : ℕ) :=
  ∀ i, j ≤ i → i < r → ∃ B, Caps c T B (quota r x (i+1)) (ceiling r x) ∧
      labels r h * bulk r x * quota r x (i+1) ≤ mass c T B

lemma ranked (hr : 2 ≤ r) (px : 1 ≤ x) (hp : 1 ≤ h)
    (sn : S.card ≤ size r x) (rich : Inputs c (S \ U) r x h j)
    (o : Board c (S \ U) (r+1) L h) (ji : j ≤ i) (ir : i < r) :
    ∃ m X, Group c (S \ U) r x h i X ∧ (∀ v ∈ X, o.rank v = m) ∧ 1 ≤ m ∧ m ∈ Set.range o.rank := by
  obtain ⟨B,K,lo⟩ := rich _ ji ir
  have H := inflated K (qle px ir)
  have big := crowd hr px hp ir ((card_le_card sdiff_subset).trans sn) K lo o le_rfl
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

theorem survivingRoot (hr : 2 ≤ r) (px : 1 ≤ x) (jr : j < r)
    (sn : S.card ≤ size r x) (sym : ∀ x y, c x y = c y x)
    (rich : Inputs c (S \ U) r x (L+6*r) j) :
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
    ranked hr px hp sn rich o a z
  let T := Ico j r
  have diff (i) (hi : i ∈ T) (m) (hm : m ∈ T) (lt : i < m) : f i ≠ f m := by
    obtain ⟨l,a⟩ := mem_Ico.mp hi
    obtain ⟨d,p⟩ := mem_Ico.mp hm
    exact ((groups i l a).link px hr hp (groups m d p) lt).diff sym o le_rfl (tag i l a) (tag m d p)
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

end Rainbow.Crossing
