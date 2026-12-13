import Rainbow.Fork
open Finset
namespace Rainbow.ChainRate
variable {V C : Type*} [DecidableEq V] [DecidableEq C] {c : V → V → C}
  {S Y Z T : Finset V} {B D : Finset C} {v w : V} {h b A a : ℕ}

lemma cross_find (H : Caps c S B b A) (i : C) (Y Z : Finset V)
    (ys : Y ⊆ S) (zs : Z ⊆ S) (L R : V → Finset V)
    (ll : ∀ y ∈ Y, (L y).card ≤ 6*b) (rr : ∀ z ∈ Z, (R z).card ≤ b)
    (ly : 8*b < Y.card) (lz : 16*b < Z.card) :
    ∃ y ∈ Y, ∃ z ∈ Z, z ∉ L y ∧ y ∉ R z ∧ (y ≠ z → c y z ≠ i) := by
  let X := Y.biUnion fun y => (L y).image (Prod.mk y)
  let W := Z.biUnion fun z => (R z).image (fun y => (y,z))
  have ex : X.card ≤ Y.card*(6*b) :=
    card_biUnion_le_card_mul _ _ _ fun y hy => card_image_le.trans (ll y hy)
  have ew : W.card ≤ Z.card*b :=
    card_biUnion_le_card_mul _ _ _ fun z hz => card_image_le.trans (rr z hz)
  have lim : (X ∪ W ∪ pairs c S {i}).card < (Y ×ˢ Z).card := by
    rw [card_product]
    apply lt_of_le_of_lt ((card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add ex ew)) (H.all i)))
    linarith only [H.sq,Nat.mul_lt_mul_of_pos_left lz (by omega : 0 < Y.card),
      Nat.mul_le_mul_right Z.card ly.le,Nat.mul_le_mul_right b ly.le]
  obtain ⟨⟨y,z⟩,p,out⟩ := not_subset.mp (show ¬ Y ×ˢ Z ⊆ X ∪ W ∪ pairs c S {i}
    from fun sub => not_le_of_gt lim (card_le_card sub))
  obtain ⟨hy,hz⟩ := mem_product.mp p
  exact ⟨y,hy,z,hz,fun e => out (mem_union_left _ (mem_union_left _
    (mem_biUnion.mpr ⟨y,hy,mem_image_of_mem _ e⟩))),fun e => out (mem_union_left _
    (mem_union_right _ (mem_biUnion.mpr ⟨z,hz,mem_image_of_mem _ e⟩))),
    fun ne eq => out (mem_union_right _ (mem_pairs.mpr
      ⟨ys hy,zs hz,ne,mem_singleton.mpr eq⟩))⟩

/-- For two fixed roots the disagreeing useful leaves cost only O(b).
The constant colour on the w side is paid for once over a rectangle. -/
lemma disagree (H : Caps c S B b A) (K : Caps c S D b A)
    (bad : ¬ Fork c S h) (hv : v ∈ S) (hw : w ∈ S) (rw : RootSupply c S w h)
    (vw : v ≠ w) (wide : 16*b < (nbr c S B w).card) (i : C)
    (sub : Y ⊆ nbr c S D v) (fin : ∀ y ∈ Y, FinishAt c (nbr c S D v) v 4 y)
    (fixed : ∀ y ∈ Y, w ≠ y ∧ c w y = i ∧ c v y ≠ i) : Y.card ≤ 8*b := by
  by_contra! large
  let Z := nbr c S B w
  let L := fun y => ({y,v} : Finset V) ∪ nbr c S {c v y} y ∪
    (nbr c S {c v y} w ∪ nbr c S (B ∩ {i}) w)
  let R := fun z => nbr c S {c w z} z
  have ys : Y ⊆ S := fun _ hy => (mem_nbr.mp (sub hy)).1
  have ll (y) (hy : y ∈ Y) : (L y).card ≤ 6*b := by
    have sm := K.small _ (mem_nbr.mp (sub hy)).2.2
    have ic : (nbr c S (B ∩ {i}) w).card ≤ b := by
      by_cases j : i ∈ B
      · rw [inter_eq_right.mpr (singleton_subset_iff.mpr j)]
        exact degree_bound H.sym hw (H.small _ j)
      have emp : B ∩ {i} = ∅ := by
        ext x
        simp
        intro p q
        subst x
        exact j p
      simp [emp,nbr]
    have two : ({y,v} : Finset V).card ≤ 2 :=
      (card_insert_le _ _).trans (by simp)
    apply (card_union_le _ _).trans
    apply (Nat.add_le_add ((card_union_le _ _).trans
      (Nat.add_le_add two (degree_bound H.sym (ys hy) sm))) ((card_union_le _ _).trans
      (Nat.add_le_add (degree_bound H.sym hw sm) ic))).trans
    have := H.pos
    omega
  obtain ⟨y,hy,z,hz,out,back,ci⟩ := cross_find H i Y Z ys (filter_subset _ _) L R
    ll (fun z hz => degree_bound H.sym (mem_nbr.mp hz).1
      (H.small _ (mem_nbr.mp hz).2.2)) large wide
  obtain ⟨wy,eq,ne⟩ := fixed _ hy
  obtain ⟨zs,wz,sm⟩ := mem_nbr.mp hz
  have zne : z ≠ y ∧ z ≠ v := by
    have m : z ∉ ({y,v} : Finset V) := fun e => out (mem_union_left _ (mem_union_left _ e))
    simpa using m
  have yz := zne.1.symm
  have wyz : c w z ≠ c y z := fun e => back
    (mem_nbr.mpr ⟨ys hy,zne.1,mem_singleton.mpr ((H.sym _ _).trans e.symm)⟩)
  have wi : c w z ≠ i := fun e => out (mem_union_right _ (mem_union_right _
    (mem_nbr.mpr ⟨zs,wz,mem_inter.mpr ⟨sm,mem_singleton.mpr e⟩⟩)))
  exact bad (close_fork H.sym hw rw hv vw zne.2.symm (mem_nbr.mp (sub hy)).2.1
    ⟨ys hy,zs,wy,wz,yz,by rw [eq]; exact wi.symm,by rw [eq]; exact (ci yz).symm,wyz⟩
    (fin y hy) (by rwa [eq]) (fun e => out (mem_union_right _ (mem_union_left _
      (mem_nbr.mpr ⟨zs,wz,mem_singleton.mpr e.symm⟩))))
    (fun e => out (mem_union_left _ (mem_union_right _
      (mem_nbr.mpr ⟨zs,yz,mem_singleton.mpr e.symm⟩)))))

end Rainbow.ChainRate
