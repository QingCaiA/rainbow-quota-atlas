import Rainbow.Finance110
import Rainbow.Joint

open Finset
namespace Rainbow.Directions
open Long Packing
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
    {S H Y : Finset V} {F : Finset C} {c : V → V → C}
    {t a k n x r d q L R : ℕ}

/-- H and Y need not be disjoint. The first two vertices are deep.
All three terminals may be selected before their other branches. -/
def Turn (c : V → V → C) (H Y : Finset V) (F : Finset C) :=
  ∃ v ∈ H, ∃ u ∈ H, ∃ y ∈ Y, v ≠ u ∧ v ≠ y ∧ u ≠ y ∧
    c v u ∉ F ∧ c v y ∉ F ∧ c v u ≠ c v y

lemma frontier (sym : ∀ x y, c x y = c y x) (hs : H ⊆ S) (ys : Y ⊆ S)
    (tp : 0 < t) (apart : 3*t ≤ a) (large : 3*t ≤ H.card) (wide : 3*a ≤ Y.card)
    (dark : mass c S F < t*t) (pair : ∀ i, mass c S (insert i F) ≤ 2*(t*a)) :
    Turn c H Y F := by
  obtain ⟨D,dh,sz⟩ := exists_subset_card_eq large
  let Z := Y \ D
  have zs : Z ⊆ S := sdiff_subset.trans ys
  have dense : 2*a ≤ Z.card := by
    have h := card_sdiff_add_card_inter Y D
    have l := card_le_card (show Y ∩ D ⊆ D from inter_subset_right)
    unfold Z;omega
  let E := D.filter fun v => t ≤ (nbr c S F v).card
  let X := D \ E
  have low : E.card < t := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le t)
    calc
      E.card*t = ∑ _v ∈ E, t := by simp
      _ ≤ ∑ v ∈ E, (nbr c S F v).card := sum_le_sum fun _ h => (mem_filter.mp h).2
      _ ≤ mass c S F := by
        rw [mass_rows];exact sum_le_sum_of_subset ((filter_subset ..).trans (dh.trans hs))
      _ < t*t := dark
  have xd : X ⊆ D := sdiff_subset
  have big : 2*t < X.card := by
    unfold X;rw [card_sdiff (show E ⊆ D from filter_subset ..)];omega
  have cheap (v) (h : v ∈ X) : (nbr c S F v).card < t :=
    lt_of_not_ge fun e => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨xd h,e⟩)
  have gap (v) (h : v ∈ D) (z) (m : z ∈ Z) : v ≠ z :=
    fun e => (mem_sdiff.mp m).2 (e ▸ h)
  have near (v) (hv : v ∈ X) (u) (hu : u ∈ X) :
      ∃ w ∈ X, v ≠ w ∧ u ≠ w ∧ c v w ∉ F ∧ c u w ∉ F := by
    obtain ⟨w,m,o⟩ := not_subset.mp
      (show ¬ X ⊆ insert v (insert u (nbr c S F v ∪ nbr c S F u)) from by
        intro l
        have b := (card_le_card l).trans ((card_insert_le ..).trans
          (Nat.add_le_add_right ((card_insert_le ..).trans (Nat.add_le_add_right (card_union_le ..) 1)) 1))
        have := cheap v hv
        have := cheap u hu
        omega)
    simp only [mem_insert,mem_union,not_or] at o
    exact ⟨w,m,Ne.symm o.1,Ne.symm o.2.1,
      fun f => o.2.2.1 (mem_nbr.mpr ⟨hs (dh (xd m)),Ne.symm o.1,f⟩),
      fun f => o.2.2.2 (mem_nbr.mpr ⟨hs (dh (xd m)),Ne.symm o.2.1,f⟩)⟩
  obtain ⟨v,hv⟩ := card_pos.mp (by omega : 0 < X.card)
  obtain ⟨y,hy,free⟩ := not_subset.mp (show ¬ Z ⊆ nbr c S F v from
    fun g => by have := card_le_card g;have := cheap v hv;omega)
  have vy : c v y ∉ F := fun j => free (mem_nbr.mpr ⟨zs hy,gap v (xd hv) y hy,j⟩)
  apply Classical.byContradiction
  intro nope
  have equal (u) (hu : u ∈ X) (w) (hw : w ∈ D) (z) (hz : z ∈ Z)
      (ne : u ≠ w) (e : c u w ∉ F) (g : c u z ∉ F) : c u w = c u z :=
    of_not_not fun out => nope ⟨u,dh (xd hu),w,dh hw,z,(mem_sdiff.mp hz).1,ne,
      gap u (xd hu) z hz,gap w hw z hz,e,g,out⟩
  have same (u) (hu : u ∈ X) (z) (hz : z ∈ Z) (g : c u z ∉ F) : c u z = c v y := by
    obtain ⟨w,hw,uw,vw,e,j⟩ := near u hu v hv
    have b : c w u = c w v := by
      by_cases b : u=v
      · rw [b]
      by_cases p : ∃ l ∈ Z, c w l ∉ F
      · obtain ⟨l,hl,f⟩ := p
        have aux (i) (hi : i ∈ D) (ne : i ≠ w) (m : c i w ∉ F) : c w i = c w l :=
          of_not_not fun out => nope ⟨w,dh (xd hw),i,dh hi,l,(mem_sdiff.mp hl).1,ne.symm,
            gap w (xd hw) l hl,gap i hi l hl,by rwa [sym],f,out⟩
        exact (aux _ (xd hu) uw e).trans (aux _ (xd hv) vw j).symm
      push_neg at p
      have sub : Z ⊆ nbr c S F w := fun l hl => mem_nbr.mpr ⟨zs hl,gap w (xd hw) l hl,p _ hl⟩
      have l := card_le_card sub
      have g' := cheap w hw
      omega
    exact (equal _ hu _ (xd hw) _ hz uw e g).symm.trans ((sym ..).trans
      (b.trans ((sym ..).trans (equal _ hv _ (xd hw) _ hy vw j vy))))
  have sub : X ×ˢ Z ⊆ pairs c S (insert (c v y) F) := by
    rintro ⟨u,z⟩ h
    obtain ⟨m,g⟩ := mem_product.mp h
    refine mem_pairs.mpr ⟨hs (dh (xd m)),zs g,gap u (xd m) z g,?_⟩
    by_cases e : c u z ∈ F
    · exact mem_insert_of_mem e
    exact mem_insert.mpr (.inl (same u m z g e))
  have i := (card_le_card sub).trans (pair _)
  rw [card_product] at i
  linarith only [i,Nat.mul_le_mul big.le dense,Nat.mul_pos tp (show 0 < a by omega)]

end Rainbow.Directions
