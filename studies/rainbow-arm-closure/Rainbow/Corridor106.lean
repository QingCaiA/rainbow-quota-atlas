import Rainbow.Connect

/-!
# Paths between prescribed vertices avoiding a set of colours

Delete the forbidden colours from the palette of small colours at both
ends. For the first two steps charge all forbidden middle edges at once
to their global mass. In the interior, the extra colour degree at each
layer pays for avoiding the same forbidden set at every step.
-/

open Finset
namespace Rainbow
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T Y U : Finset V} {c : V → V → C} {B F : Finset C}
  {b A h : ℕ} {v w : V}

lemma bridge_room (H : Caps c S B b A) (hh : 3 ≤ h) (hw : w ∈ S)
    (dw : bridgeRate h*b < (nbr c S B w).card) (j : ℕ) (jh : j ≤ h) :
    ∃ T ⊆ nbr c S B w, (∀ y ∈ T, FinishAt c (nbr c S B w) w h y) ∧
      4*b+4 < (deep c T ∅ h j).card := by
  classical
  let N := nbr c S B w
  let T := N.filter (FinishAt c N w h)
  have sub : T ⊆ N := filter_subset _ _
  have few : (N \ T).card ≤ 1 + 2*(h + h*b + b) + 2*h*b := by
    refine bridge_bad H hw sdiff_subset ?_
    intro y hy e
    exact (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨(mem_sdiff.mp hy).1,e⟩)
  have count := card_sdiff_add_card_eq_card sub
  have ts : T ⊆ S := fun _ hy => (mem_nbr.mp (sub hy)).1
  have loss := deep_loss (H.sub ts Subset.rfl) hh (F := ∅) (by simp) j
  refine ⟨T, sub, fun _ hy => (mem_filter.mp hy).2, ?_⟩
  change bridgeRate h*b < N.card at dw
  unfold bridgeRate at dw
  linarith only [count,loss,few,dw,H.pos,Nat.mul_le_mul_left h H.pos,
    Nat.mul_le_mul_right (5*h*b) jh]

noncomputable def freeRate (h : ℕ) : ℕ := bridgeRate (2*h) + h

private lemma free_degree (H : Caps c S B b A) (hv : v ∈ S)
    (dv : freeRate h*b < (nbr c S B v).card) (hf : F.card ≤ h) :
    bridgeRate (2*h)*b < (nbr c S (B \ F) v).card := by
  let X := (B ∩ F).biUnion fun i => nbr c S {i} v
  have loss : X.card ≤ h*b := by
    apply (card_biUnion_le_card_mul (B ∩ F) _ b (fun i hi =>
      degree_bound H.sym hv (H.small i (mem_inter.mp hi).1))).trans
    exact Nat.mul_le_mul_right _ ((card_le_card inter_subset_right).trans hf)
  have cover : nbr c S B v ⊆ nbr c S (B \ F) v ∪ X := by
    intro u hu
    obtain ⟨us,vu,col⟩ := mem_nbr.mp hu
    by_cases forbidden : c v u ∈ F
    · exact mem_union_right _ (mem_biUnion.mpr ⟨_,mem_inter.mpr ⟨col,forbidden⟩,
        mem_nbr.mpr ⟨us,vu,mem_singleton_self _⟩⟩)
    · exact mem_union_left _ (mem_nbr.mpr ⟨us,vu,mem_sdiff.mpr ⟨col,forbidden⟩⟩)
  have enough := (card_le_card cover).trans (card_union_le _ _)
  rw [freeRate,add_mul] at dv
  omega

private lemma free_pair (H : Caps c S B b A) (hf : F.card ≤ h)
    (R D : V → Finset V)
    (r : ∀ u ∈ U, (R u).card ≤ 2*b+2) (d : ∀ y ∈ Y, (D y).card ≤ b+1)
    (nu : 4*b+4 < U.card) (ny : 4*b+4 < Y.card) (room : 2*h*b ≤ U.card) :
    ∃ u ∈ U, ∃ y ∈ Y, y ∉ R u ∧ u ∉ D y ∧ (u,y) ∉ pairs c S F := by
  let L := U.biUnion fun u => (R u).image (Prod.mk u)
  let M := Y.biUnion fun y => (D y).image (fun u => (u,y))
  have rl : L.card ≤ U.card*(2*b+2) :=
    card_biUnion_le_card_mul _ _ _ fun u hu => card_image_le.trans (r u hu)
  have dm : M.card ≤ Y.card*(b+1) :=
    card_biUnion_le_card_mul _ _ _ fun y hy => card_image_le.trans (d y hy)
  have forbidden : (pairs c S F).card ≤ U.card*b := by
    calc
      _ ≤ F.card*(2*A) := mass_bound c S F A (fun i _ => H.all i)
      _ ≤ h*(2*b^2) := Nat.mul_le_mul hf (Nat.mul_le_mul_left _ H.sq)
      _ = 2*h*b*b := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ room
  have small : (L ∪ M ∪ pairs c S F).card < (U ×ˢ Y).card := by
    rw [card_product]
    apply lt_of_le_of_lt ((card_union_le _ _).trans
      (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add rl dm)) forbidden))
    linarith only [Nat.mul_lt_mul_of_pos_left ny (show 0 < U.card by omega),
      Nat.mul_lt_mul_of_pos_left nu (show 0 < Y.card by omega), Nat.zero_le U.card]
  obtain ⟨⟨u,y⟩,inset,out⟩ := not_subset.mp (fun sub => (not_le_of_gt small) (card_le_card sub))
  obtain ⟨hu,hy⟩ := mem_product.mp inset
  simp only [mem_union,not_or] at out
  exact ⟨u,hu,y,hy,fun e => out.1.1 (mem_biUnion.mpr ⟨u,hu,mem_image_of_mem _ e⟩),
    fun e => out.1.2 (mem_biUnion.mpr ⟨y,hy,mem_image_of_mem _ e⟩),out.2⟩

private lemma free_seed (H : Caps c S B b A) (hv : v ∈ S) (hw : w ∈ S)
    (ne : v ≠ w) (hf : F.card ≤ h) (sub : Y ⊆ nbr c S (B \ F) w)
    (large : bridgeRate (2*h)*b < (nbr c S (B \ F) v).card) (ny : 4*b+4 < Y.card) :
    ∃ f, Trail c S F f 2 ∧ f 0 = v ∧ f 2 ∈ Y ∧ w ∉ verts f 2 ∧
      c (f 2) w ∉ links c f 2 ∧ c (f 2) w ∉ F := by
  let U := nbr c S (B \ F) v
  have room : 2*h*b ≤ U.card :=
    (Nat.mul_le_mul_right b (show 2*h ≤ bridgeRate (2*h) by unfold bridgeRate; omega)).trans
      large.le
  have nu : 4*b+4 < U.card := by
    have z : 12*b ≤ U.card :=
      (Nat.mul_le_mul_right b (show 12 ≤ bridgeRate (2*h) by unfold bridgeRate; omega)).trans
        large.le
    have := H.pos
    omega
  let R := fun u => insert v (insert u (nbr c S {c v u} u ∪ nbr c S {c v u} w))
  let D := fun y => insert w (nbr c S {c w y} y)
  have r : ∀ u ∈ U, (R u).card ≤ 2*b+2 := by
    intro u hu
    obtain ⟨us,_,col⟩ := mem_nbr.mp hu
    have cap := H.small _ (mem_sdiff.mp col).1
    have z := (card_union_le _ _).trans
      (Nat.add_le_add (degree_bound H.sym us cap) (degree_bound H.sym hw cap))
    apply (card_insert_le _ _).trans
    apply Nat.add_le_add_right
    apply (card_insert_le _ _).trans
    omega
  have d : ∀ y ∈ Y, (D y).card ≤ b+1 := by
    intro y hy
    obtain ⟨ys,_,col⟩ := mem_nbr.mp (sub hy)
    exact (card_insert_le _ _).trans (Nat.add_le_add_right (degree_bound H.sym ys
      (H.small _ (mem_sdiff.mp col).1)) 1)
  obtain ⟨u,hu,y,hy,left,right,out⟩ := free_pair H hf R D r d nu ny room
  obtain ⟨us,vu,cu⟩ := mem_nbr.mp hu
  obtain ⟨ys,wy,cy⟩ := mem_nbr.mp (sub hy)
  simp only [R,D,mem_insert,mem_union,mem_nbr,mem_singleton,not_or] at left right
  have uy : u ≠ y := Ne.symm left.2.1
  have a : c u y ≠ c v u := fun e => left.2.2.1 ⟨ys,uy,e⟩
  have e : c w y ≠ c v u := fun q => left.2.2.2 ⟨ys,wy,q⟩
  have g : c w y ≠ c u y := fun q =>
    right.2 ⟨us,uy.symm,(H.sym y u).trans q.symm⟩
  have ok : c u y ∉ F := fun t => out (mem_pairs.mpr ⟨us,ys,uy,t⟩)
  obtain ⟨f,p,f0,f2,links2,verts2⟩ := seed hv us vu (mem_sdiff.mp cu).2
    ys (Ne.symm left.1) uy ok a
  refine ⟨f,p,f0,by rwa [f2],?_,?_,?_⟩
  · rw [verts2]
    simp [wy,Ne.symm right.1,ne.symm]
  · rw [f2,H.sym y w,links2]
    simp [e,g]
  · rw [f2,H.sym y w]
    exact (mem_sdiff.mp cy).2

private lemma free_walk (H : Caps c S B b A) (hw : w ∈ S) (hf : F.card ≤ h)
    (sub : T ⊆ nbr c S B w) (good : ∀ y ∈ T, FinishAt c (nbr c S B w) w (2*h) y)
    {f : ℕ → V} {m j : ℕ} (p : Trail c S F f m) (src : f 0 = v)
    (free : w ∉ verts f m) (pos : f m ∈ deep c T ∅ (2*h) j) (size : m+j+2 ≤ h) :
    ∃ g, Trail c S F g (m+j+2) ∧ g 0 = v ∧ g (m+j+2) = w := by
  induction j generalizing f m with
  | zero =>
    have limit : (links c f m ∪ F).card ≤ 2*h :=
      (card_union_le _ _).trans (by have := links_le c f m; omega)
    obtain ⟨x,hx,out,ex,ew,ne⟩ := good _ pos (verts f m) (links c f m ∪ F)
      ((verts_le f m).trans (by omega)) limit
    simp only [mem_union,not_or] at ex ew
    obtain ⟨xs,wx,_⟩ := mem_nbr.mp hx
    have path := p.step xs out ex.2 ex.1
    have no : w ∉ verts (snoc f m x) (m+1) := by rw [verts_snoc]; simp [wx,free]
    have fresh : c (snoc f m x (m+1)) w ∉ links c (snoc f m x) (m+1) := by
      rw [snoc_last,H.sym x w,links_snoc]
      simp [ew.1,ne.symm]
    refine ⟨_,path.step hw no (by rw [snoc_last,H.sym x w]; exact ew.2) fresh,?_,snoc_last ..⟩
    rwa [snoc_old _ _ (Nat.zero_le _),snoc_old _ _ (Nat.zero_le _)]
  | succ j ih =>
    let R := deep c T ∅ (2*h) j
    change f m ∈ core c R ∅ (2*(2*h)) at pos
    have rich : f m ∈ core c R F (2*h) := by
      obtain ⟨fm,deg⟩ := mem_filter.mp pos
      rw [sdiff_empty] at deg
      have d := card_le_card_sdiff_add_card (s := palette c R (f m)) (t := F)
      exact mem_filter.mpr ⟨fm,by omega⟩
    obtain ⟨x,hx,out,ok,unused,_⟩ := step_out (f := f) (m := m) rich (by omega) (c v w)
    obtain ⟨xs,wx,_⟩ := mem_nbr.mp (sub (deep_sub _ _ _ _ _ hx))
    rw [show m+(j+1)+2 = m+1+j+2 by omega]
    apply ih (p.step xs out ok unused)
    · rwa [snoc_old _ _ (Nat.zero_le m)]
    · rw [verts_snoc]; simp [wx,free]
    · rwa [snoc_last]
    · omega

/-- Two prescribed endpoints and at most h forbidden colours. -/
theorem free_bridge (H : Caps c S B b A) (hh : 3 ≤ h) (hv : v ∈ S)
    (hw : w ∈ S) (ne : v ≠ w)
    (dv : freeRate h*b < (nbr c S B v).card)
    (dw : freeRate h*b < (nbr c S B w).card)
    (l : ℕ) (hl : 3 ≤ l) (lh : l ≤ h) (F : Finset C) (hf : F.card ≤ h) :
    ∃ f : ℕ → V, Trail c S F f l ∧ f 0 = v ∧ f l = w := by
  have K := H.sub Subset.rfl (show B \ F ⊆ B from sdiff_subset)
  obtain ⟨T,sub,good,big⟩ := bridge_room K (by omega : 3 ≤ 2*h) hw
    (free_degree H hw dw hf) (l-4) (by omega)
  obtain ⟨f,p,src,loc,free,last,ok⟩ := free_seed H hv hw ne hf
    ((deep_sub _ _ _ _ _).trans sub) (free_degree H hv dv hf) big
  rcases hl.eq_or_lt with rfl | long
  · refine ⟨_,p.step hw free ok last,?_,snoc_last ..⟩
    rwa [snoc_old _ _ (Nat.zero_le _)]
  · have path := free_walk K hw hf sub good p src free loc (by omega)
    rwa [show 2+(l-4)+2 = l by omega] at path

end Rainbow
