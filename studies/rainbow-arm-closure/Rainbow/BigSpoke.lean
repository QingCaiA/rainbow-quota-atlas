import Rainbow.Root

/-!
# A blocked root has at most one very large unlisted spoke class

Use the original forbidden palette for the return paths. Adding the
colours of the spokes into the deleted set preserves every unlisted
degree upon deletion. A second large class would send too many edges
to the deep layers of the first using just the two spoke colours and
the original palette.
-/

open Finset
namespace Rainbow
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S U : Finset V} {c : V → V → C} {B F : Finset C}
  {b A h m j l : ℕ} {v u y : V} {r : C} {f : ℕ → V}

private lemma close_spoke (p : Trail c S F f m)
    (hc : c (f m) (f 0) ∉ F) (d : c (f m) (f 0) ∉ links c f m) :
    RootCycle c S F (f 0) (m+1) := by
  refine ⟨snoc f m (f 0),snoc_old _ _ (Nat.zero_le m),
    by rw [snoc_last,snoc_old _ _ (Nat.zero_le m)],?_,p.diff_snoc d,?_⟩
  · intro i hi k hk e
    simp only [mem_coe,mem_range] at hi hk
    rw [snoc_old _ _ (Nat.le_of_lt_succ hi),snoc_old _ _ (Nat.le_of_lt_succ hk)] at e
    exact p.inj (mem_range.mpr hi) (mem_range.mpr hk) e
  · intro i hi
    rw [snoc_old _ _ (Nat.le_of_lt_succ hi)]
    refine ⟨p.sub _ (by omega),?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|rfl
    · rw [snoc_old _ _ (Nat.succ_le_of_lt hi)]; exact p.ok i hi
    · rwa [snoc_last]

private lemma return_spoke (sym : ∀ x y, c x y = c y x) (p : Trail c S F f m)
    (endpt : f m ∈ deep c (nbr c S {r} (f 0)) F h j)
    (size : m+j+1 ≤ h) (hr : r ∉ F) (free : r ∉ links c f m) :
    RootCycle c S F (f 0) (m+j+1) := by
  induction j generalizing f m with
  | zero =>
    have e := mem_singleton.mp (mem_nbr.mp endpt).2.2
    apply close_spoke p
    · rwa [sym,e]
    · rwa [sym,e]
  | succ j ih =>
    change f m ∈ core c (deep c (nbr c S {r} (f 0)) F h j) F (2*h) at endpt
    obtain ⟨z,hz,hv,hf,hl,ne⟩ := step_out (f := f) (m := m) endpt (by omega) r
    have az := (mem_nbr.mp (deep_sub _ _ _ _ _ hz)).1
    rw [show m+(j+1)+1 = m+1+j+1 by omega,← snoc_old f z (Nat.zero_le m)]
    apply ih (p.step az hv hf hl)
    · rw [snoc_last,snoc_old _ _ (Nat.zero_le m)]; exact hz
    · omega
    · rw [links_snoc,mem_insert]; exact fun d => d.elim (Ne.symm ne) free

private lemma force_spoke (sym : ∀ x y, c x y = c y x)
    (bad : ¬ RootCycle c S F v l) (hl : 3 ≤ l) (lh : l ≤ h)
    (hv : v ∈ S) (hu : u ∈ S) (hvu : v ≠ u)
    (hr : r ∉ F) (hd : c v u ∉ F) (hne : c v u ≠ r)
    (hy : y ∈ deep c (nbr c S {r} v) F h (l-3)) :
    c u y ∈ insert (c v u) (insert r F) := by
  by_contra out
  simp only [mem_insert,not_or] at out
  obtain ⟨a,e,d⟩ := mem_nbr.mp (deep_sub _ _ _ _ _ hy)
  have ne : u ≠ y := fun z => hne (z.symm ▸ mem_singleton.mp d)
  obtain ⟨f,p,z,w,g,_⟩ := seed hv hu hvu hd a e ne out.2.2 out.1
  have endpt : f 2 ∈ deep c (nbr c S {r} (f 0)) F h (l-3) := by rwa [z,w]
  have free : r ∉ links c f 2 := by
    rw [g,mem_insert,mem_singleton]
    exact fun t => t.elim (Ne.symm out.2.1) (Ne.symm hne)
  have P := return_spoke sym p endpt (by omega) hr free
  rw [z,show 2+(l-3)+1 = l by omega] at P
  exact bad P

noncomputable def spokeRate (h : ℕ) := 5*h^2 + 2*(h+2)

private lemma unique_spoke (H : Caps c S B b A) (hh : 3 ≤ h) (hv : v ∈ S)
    (hf : F.card ≤ h) (hl : 3 ≤ l) (lh : l ≤ h) (bad : ¬ RootCycle c S F v l)
    {i k : C} (di : i ∉ F) (dk : k ∉ F)
    (hi : spokeRate h*b < (nbr c S {i} v).card)
    (hk : spokeRate h*b < (nbr c S {k} v).card) : i = k := by
  by_contra ne
  let X := nbr c S {i} v
  let Y := deep c (nbr c S {k} v) F h (l-3)
  let P := insert i (insert k F)
  have sub : X ×ˢ Y ⊆ pairs c S P := by
    rintro ⟨u,y⟩ p
    obtain ⟨xu,yy⟩ := mem_product.mp p
    obtain ⟨us,vu,ci⟩ := mem_nbr.mp xu
    obtain ⟨ys,_,ck⟩ := mem_nbr.mp (deep_sub _ _ _ _ _ yy)
    have eq := mem_singleton.mp ci
    have distinct : c v u ≠ k := by rwa [eq]
    have uy : u ≠ y := fun z => distinct (z.symm ▸ mem_singleton.mp ck)
    have hit := force_spoke H.sym bad hl lh hv us vu dk (by rwa [eq]) distinct yy
    rw [eq] at hit
    exact mem_pairs.mpr ⟨us,ys,uy,hit⟩
  have lim : P.card ≤ h+2 := by
    apply (card_insert_le _ _).trans
    have := card_insert_le k F
    omega
  have bound : X.card*Y.card ≤ (h+2)*(2*b^2) := by
    rw [← card_product]
    exact (card_le_card sub).trans ((mass_bound c S P A (fun i _ => H.all i)).trans
      (Nat.mul_le_mul lim (Nat.mul_le_mul_left 2 H.sq)))
  have loss : (nbr c S {k} v).card ≤ Y.card + (l-3)*(5*h*b) :=
    deep_loss (H.sub (filter_subset _ _) Subset.rfl) hh hf _
  have big : 2*(h+2)*b < Y.card := by
    unfold spokeRate at hk
    linarith only [hk,loss,Nat.mul_le_mul_right (5*h*b) (show l-3 ≤ h by omega)]
  have bx : b ≤ X.card := by
    unfold X
    exact (Nat.le_mul_of_pos_left _ (by unfold spokeRate; omega)).trans hi.le
  linarith only [bound,Nat.mul_le_mul_right Y.card bx,Nat.mul_lt_mul_of_pos_left big H.pos]

/-- A failed rooted supply gives a list covering the deleted vertices'
spokes and all but at most one large unprotected class. The exceptional
colour, if present, is included in the final list. -/
theorem choose_block (H : Caps c S B b A) (hh : 3 ≤ h) (hv : v ∈ S)
    (no : ¬ RootSupply c S v h) :
    ∃ D : Finset C, D.card ≤ 2*h+1 ∧ Blocked c S v D h ∧
      ∀ i ∉ D, (nbr c S {i} v).card ≤ spokeRate h*b := by
  unfold RootSupply at no
  push_neg at no
  obtain ⟨U,F,hu,hf,vu,l,hl,lh,bad⟩ := no
  let D := U.image (c v) ∪ F
  have few : D.card ≤ 2*h := by
    apply (card_union_le _ _).trans
    exact (Nat.add_le_add (card_image_le.trans hu) hf).trans (by omega)
  have block (E : Finset C) (ed : D ⊆ E) : Blocked c S v E h := by
    refine ⟨U,hu,vu,fun _ a => ed (mem_union_left _ a),l,hl,lh,?_⟩
    rintro ⟨f,z,e,inj,col,mem⟩
    exact bad ⟨f,z,e,inj,col,fun i hi => ⟨(mem i hi).1,fun a =>
      (mem i hi).2 (ed (mem_union_right _ a))⟩⟩
  have keep (i : C) (di : i ∉ D) : nbr c S {i} v ⊆ nbr c (S \ U) {i} v := by
    intro u hu
    obtain ⟨us,vu,d⟩ := mem_nbr.mp hu
    exact mem_nbr.mpr ⟨mem_sdiff.mpr ⟨us,fun a => di (mem_union_left _
      (mem_image.mpr ⟨u,a,mem_singleton.mp d⟩))⟩,vu,d⟩
  by_cases large : ∃ i ∉ D, spokeRate h*b < (nbr c S {i} v).card
  · obtain ⟨i,di,hi⟩ := large
    refine ⟨insert i D,(card_insert_le _ _).trans (Nat.add_le_add_right few 1),
      block _ (subset_insert _ _),?_⟩
    intro k hk
    have dk : k ∉ D := fun a => hk (mem_insert_of_mem a)
    by_contra! big
    have eq := unique_spoke (H.sub sdiff_subset Subset.rfl) hh (mem_sdiff.mpr ⟨hv,vu⟩)
      hf hl lh bad (fun a => dk (mem_union_right _ a)) (fun a => di (mem_union_right _ a))
      (big.trans_le (card_le_card (keep k dk))) (hi.trans_le (card_le_card (keep i di)))
    exact hk (mem_insert.mpr (Or.inl eq))
  exact ⟨D,few.trans (Nat.le_succ _),block _ Subset.rfl,
    fun i di => le_of_not_gt (fun hi => large ⟨i,di,hi⟩)⟩

end Rainbow
