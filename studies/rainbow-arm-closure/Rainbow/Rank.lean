import Rainbow.Incidence

/-! A bound for the largest monochromatic star with unlisted leaves
gives a bound for the number of vertices. -/

open Finset
namespace Rainbow.Layer

variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T : Finset V} {B : Finset C} {c : V → V → C} {D : V → Finset C}
  {b A q L : ℕ} {v : V}

noncomputable def leaves (c : V → V → C) (S : Finset V) (D : V → Finset C)
    (v : V) (i : C) :=
  (nbr c S {i} v).filter fun y => i ∉ D y

noncomputable def height (c : V → V → C) (S : Finset V) (D : V → Finset C) (v : V) :=
  (palette c S v).sup fun i => (leaves c S D v i).card

lemma leaves_le (c : V → V → C) (S : Finset V) (D : V → Finset C) (v : V) (i : C) :
    (leaves c S D v i).card ≤ height c S D v := by
  by_cases e : (leaves c S D v i).card = 0
  · rw [e]; exact Nat.zero_le _
  obtain ⟨u,hu⟩ := card_pos.mp (Nat.pos_of_ne_zero e)
  obtain ⟨us,vu,d⟩ := mem_nbr.mp (mem_filter.mp hu).1
  have h : i ∈ palette c S v :=
    mem_image.mpr ⟨u,mem_erase.mpr ⟨vu.symm,us⟩,mem_singleton.mp d⟩
  exact Finset.le_sup (f := fun j => (leaves c S D v j).card) h

lemma height_le (c : V → V → C) (S : Finset V) (D : V → Finset C) (v : V) :
    height c S D v ≤ S.card := by
  apply Finset.sup_le
  exact fun _ _ => (card_filter_le _ _).trans (card_filter_le _ _)

lemma height_attained (hp : 0 < height c S D v) :
    ∃ i, (leaves c S D v i).card = height c S D v := by
  have p : (palette c S v).Nonempty := by
    by_contra h
    rw [height, Finset.not_nonempty_iff_eq_empty.mp h] at hp
    simp at hp
  obtain ⟨i,_,a⟩ := exists_mem_eq_sup _ p (fun j => (leaves c S D v j).card)
  exact ⟨i,a.symm⟩

/-- Colours mentioned at most L times have degree at most 2L in T.
For the remaining colours we use the global bound on each colour class. -/
lemma low_card (H : Caps c S B b A) (G : Lists c S q D b) (hq : 12 ≤ q)
    (ht : T ⊆ S) (hL : b ≤ L) (low : ∀ v ∈ T, height c S D v ≤ L) :
    T.card ≤ (100*q)^2*L := by
  let I := T.biUnion (palette c T)
  let P := I.filter fun i => L < (mentions D T i).card
  let J := I \ P
  have lim (x : V) (hx : x ∈ T) (i : C) (hi : i ∈ J) :
      (nbr c T {i} x).card ≤ 2*L := by
    obtain ⟨ii,ip⟩ := mem_sdiff.mp hi
    have few : (mentions D T i).card ≤ L :=
      le_of_not_gt fun big => ip (mem_filter.mpr ⟨ii,big⟩)
    have sub : nbr c T {i} x ⊆ leaves c S D x i ∪ mentions D T i := by
      intro y hy
      obtain ⟨yt,xy,r⟩ := mem_nbr.mp hy
      by_cases d : i ∈ D y
      · exact mem_union_right _ (mem_filter.mpr ⟨yt,d⟩)
      exact mem_union_left _ (mem_filter.mpr ⟨mem_nbr.mpr ⟨ht yt,xy,r⟩,d⟩)
    rw [two_mul]
    exact (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add ((leaves_le c S D x i).trans (low x hx)) few))
  have row (x : V) (hx : x ∈ T) :
      T.card ≤ (nbr c T P x).card + (2*q*(2*L)+1) := by
    have sub : T ⊆ insert x (nbr c T P x ∪ nbr c T J x) := by
      intro y hy
      by_cases ne : x = y
      · exact mem_insert.mpr (Or.inl ne.symm)
      have e : c x y ∈ I := mem_biUnion.mpr
        ⟨x,hx,mem_image.mpr ⟨y,mem_erase.mpr ⟨Ne.symm ne,hy⟩,rfl⟩⟩
      apply mem_insert_of_mem
      by_cases p : c x y ∈ P
      · exact mem_union_left _ (mem_nbr.mpr ⟨hy,ne,p⟩)
      exact mem_union_right _ (mem_nbr.mpr ⟨hy,ne,mem_sdiff.mpr ⟨e,p⟩⟩)
    have d := listed_spokes H G hq (ht hx) ht lim hx (by omega)
    exact (card_le_card sub).trans ((card_insert_le ..).trans
      ((Nat.add_le_add_right ((card_union_le _ _).trans
        (Nat.add_le_add_left d _)) _).trans (by rw [add_assoc])))
  have freq : P.card*L ≤ T.card*q := by
    calc
      _ = ∑ _i ∈ P, L := by simp
      _ ≤ ∑ i ∈ P, (mentions D T i).card := sum_le_sum fun _ hi =>
        le_of_lt (mem_filter.mp hi).2
      _ ≤ _ := Petals.mentions_total G T P
  have cap : A ≤ L^2 := H.sq.trans (by gcongr)
  have heavy := (mass_bound c T P A (fun i _ => (H.sub ht Subset.rfl).all i)).trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 cap))
  have all := sum_le_sum row
  rw [sum_add_distrib, ← mass_rows] at all
  simp only [sum_const, smul_eq_mul] at all
  refine le_of_not_gt ?_
  intro big
  have pos : 0 < T.card := lt_of_le_of_lt (Nat.zero_le _) big
  have aux : 6*q*L+1 ≤ (100*q)^2*L := by
    have p : 1 ≤ L := H.pos.trans hL
    have q' : 6*q+1 ≤ (100*q)^2 := by nlinarith
    linarith only [p,Nat.mul_le_mul_right L q']
  linarith only [all, heavy, Nat.mul_le_mul_right (2*L) freq,
    Nat.mul_lt_mul_of_pos_left (aux.trans_lt big) pos]

end Rainbow.Layer
