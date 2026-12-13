import Rainbow.Root
import Rainbow.EmbedGraph

/-!
# Bouquets over a prescribed graph

Each petal starts at an original base vertex and has all its other
vertices fresh. A base vertex may support arbitrarily many petals.
The one-cycle extension works at any prescribed vertex of an existing
embedding, provided supply holds at its image.
-/

open Finset
namespace Rainbow
variable {W V C : Type*} [DecidableEq W]
  {R X : Finset W} {D E : Finset (W × W)} {l m h : ℕ}
  {a b : ℕ → W} {S T : Finset V} {c : V → V → C}

inductive Bouquets (R : Finset W) (D : Finset (W × W)) :
    Finset W → Finset (W × W) → Prop
  | start : Bouquets R D R D
  | add {X E} (old : Bouquets R D X E) {l : ℕ} (hl : 3 ≤ l) (a : ℕ → W)
      (cl : a l = a 0) (inj : Set.InjOn a ↑(range l))
      (root : a 0 ∈ R) (fresh : ∀ i < l, i ≠ 0 → a i ∉ X) :
      Bouquets R D (X ∪ (range l).image a) (E ∪ ringEdges l a)

theorem Bouquets.mono (p : Bouquets R D X E) : R ⊆ X ∧ D ⊆ E := by
  induction p with
  | start => exact ⟨Subset.rfl, Subset.rfl⟩
  | add _ _ _ _ _ _ _ ih =>
    exact ⟨ih.1.trans (subset_union_left ..), ih.2.trans (subset_union_left ..)⟩

/-- A petal adds exactly its length minus one vertices. -/
theorem petal_card (hl : 3 ≤ l) (inj : Set.InjOn a ↑(range l))
    (root : a 0 ∈ X) (fresh : ∀ i < l, i ≠ 0 → a i ∉ X) :
    (X ∪ (range l).image a).card + 1 = X.card + l := by
  have inter : X ∩ (range l).image a = {a 0} := by
    ext x
    rw [mem_inter, mem_singleton]
    constructor
    · rintro ⟨hx,hy⟩
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
      exact congrArg a (Classical.byContradiction fun ne => fresh i (mem_range.mp hi) ne hx)
    · rintro rfl
      exact ⟨root, mem_image_of_mem a (mem_range.mpr (by omega))⟩
  have eq := card_union_add_card_inter X ((range l).image a)
  rwa [inter, card_singleton, card_image_iff.mpr inj, card_range] at eq

theorem Bouquets.info (p : Bouquets R D X E)
    (bound : D.card ≤ 2*R.card) (ends : ∀ e ∈ D, e.1 ∈ R ∧ e.2 ∈ R) :
    E.card ≤ 2*X.card ∧ ∀ e ∈ E, e.1 ∈ X ∧ e.2 ∈ X := by
  induction p with
  | start => exact ⟨bound, ends⟩
  | @add X E old l hl a cl inj root fresh ih =>
    constructor
    · have eq := petal_card hl inj (old.mono.1 root) fresh
      have few : (ringEdges l a).card ≤ l := card_image_le.trans (card_range l).le
      exact (card_union_le _ _).trans (by have := ih.1; omega)
    · intro e he
      rcases mem_union.mp he with ho | hn
      · exact ⟨mem_union_left _ (ih.2 e ho).1, mem_union_left _ (ih.2 e ho).2⟩
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hn
      exact ⟨mem_union_right _ (mem_image_of_mem a hi),
        mem_union_right _ (ring_next cl (mem_range.mp hi))⟩

theorem Bouquets.cyclic (p : Bouquets R D X E) (larger : X ≠ R) : Cyclic X E := by
  cases p with
  | start => exact (larger rfl).elim
  | add _ hl a cl inj _ _ =>
    exact ⟨_, hl, a, cl, inj, fun i hi =>
      ⟨mem_union_right _ (mem_image_of_mem a (mem_range.mpr hi)),
        mem_union_right _ (mem_image_of_mem _ (mem_range.mpr hi))⟩⟩

/-- A rim edge always has at least one endpoint outside the old graph. -/
private theorem petal_new (hl : 3 ≤ l) (fresh : ∀ i < l, i ≠ 0 → a i ∉ X)
    {x y : W} (e : (x,y) ∈ ringEdges l a) (hx : x ∈ X) (hy : y ∈ X) : False := by
  obtain ⟨i,hi,eq⟩ := mem_image.mp e
  simp only [Prod.mk.injEq] at eq
  obtain ⟨rfl,rfl⟩ := eq
  by_cases h : i = 0
  · subst i
    exact fresh 1 (by omega) (by decide) hy
  · exact fresh i (mem_range.mp hi) h hx

theorem Bouquets.oriented (p : Bouquets R D X E)
    (bound : D.card ≤ 2*R.card) (ends : ∀ e ∈ D, e.1 ∈ R ∧ e.2 ∈ R)
    (orient : Graph.Oriented D) : Graph.Oriented E := by
  induction p with
  | start => exact orient
  | @add X E old l hl a cl inj root fresh ih =>
    have prev := (old.info bound ends).2
    intro x y hxy hyx
    rcases mem_union.mp hxy with ho | hn <;> rcases mem_union.mp hyx with ko | kn
    · exact ih x y ho ko
    · exact petal_new hl fresh kn (prev _ ho).2 (prev _ ho).1
    · exact petal_new hl fresh hn (prev _ ko).2 (prev _ ko).1
    · exact Graph.oriented (one_ring hl a cl inj).1 x y hn kn

theorem glue_injection {A B : Type*} [DecidableEq A]
    {f g : A → B} {s : Finset A} {a : ℕ → A} {v : ℕ → B}
    (old : Set.InjOn f ↑s) (agree : ∀ x ∈ s, g x = f x)
    (new : Set.InjOn v ↑(range l)) (read : ∀ i < l, g (a i) = v i)
    (overlap : ∀ x ∈ s, ∀ i < l, f x = v i → x = a i) :
    Set.InjOn g ↑(s ∪ (range l).image a) := by
  have cross (x : A) (hx : x ∈ s) (y : A) (hy : y ∈ (range l).image a) :
      g x = g y → x = y := by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
    rw [agree x hx, read i (mem_range.mp hi)]
    exact overlap x hx i (mem_range.mp hi)
  intro x hx y hy eq
  rcases mem_union.mp hx with ox | nx <;> rcases mem_union.mp hy with oy | ny
  · rw [agree _ ox, agree _ oy] at eq
    exact old ox oy eq
  · exact cross _ ox _ ny eq
  · exact (cross _ oy _ nx eq.symm).symm
  · obtain ⟨i, hi, rfl⟩ := mem_image.mp nx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp ny
    rw [read _ (mem_range.mp hi), read _ (mem_range.mp hj)] at eq
    exact congrArg a (new hi hj eq)

omit [DecidableEq W] in
theorem glue_maps (hl : 3 ≤ l) (cl : a l = a 0) (inj : Set.InjOn a ↑(range l))
    (fresh : ∀ i < l, i ≠ 0 → a i ∉ X)
    {v : ℕ → V} (vc : v l = v 0) {f : W → V} (v0 : v 0 = f (a 0)) :
    ∃ g : W → V, (∀ x ∈ X, g x = f x) ∧ (∀ i ≤ l, g (a i) = v i) := by
  let u : ↥(range l) → W := fun i => a i.val
  let w : ↥(range l) → V := fun i => v i.val
  have iu : Function.Injective u :=
    fun i j eq => Subtype.ext (inj i.property j.property eq)
  let g := Function.extend u w f
  have at_i (i : ℕ) (hi : i < l) : g (a i) = v i :=
    iu.extend_apply w f ⟨i, mem_range.mpr hi⟩
  refine ⟨g, ?_, ?_⟩
  · intro x hx
    by_cases centre : x = a 0
    · rw [centre, at_i 0 (by omega), v0]
    apply Function.extend_apply'
    rintro ⟨i, rfl⟩
    exact fresh i.val (mem_range.mp i.property) (fun h => centre (congrArg a h)) hx
  · intro i hi
    rcases hi.eq_or_lt with rfl | lt
    · rw [cl, vc]
      exact at_i 0 (by omega)
    · exact at_i i lt

variable [DecidableEq V] [DecidableEq C]

/-- Prescribe every old vertex. The supply call forbids all occupied
vertices except the chosen centre and all occupied edge colours. -/
theorem extend_petal (hl : 3 ≤ l) (cl : a l = a 0) (inj : Set.InjOn a ↑(range l))
    (root : a 0 ∈ X) (fresh : ∀ i < l, i ≠ 0 → a i ∉ X)
    (ends : ∀ e ∈ E, e.1 ∈ X ∧ e.2 ∈ X)
    (nv : X.card ≤ h) (ne : E.card ≤ h) (nl : l ≤ h) {f : W → V}
    (inside : ∀ x ∈ X, f x ∈ S) (vf : Set.InjOn f ↑X) (ef : Set.InjOn (tint c f) ↑E)
    (supply : RootSupply c S (f (a 0)) h) :
    ∃ g : W → V, (∀ x ∈ X, g x = f x) ∧ (∀ x ∈ X ∪ (range l).image a, g x ∈ S) ∧
      Set.InjOn g ↑(X ∪ (range l).image a) ∧ Set.InjOn (tint c g) ↑(E ∪ ringEdges l a) := by
  have unocc : f (a 0) ∉ (X.erase (a 0)).image f := by
    intro bad
    obtain ⟨x,hx,eq⟩ := mem_image.mp bad
    exact (mem_erase.mp hx).1 (vf (mem_erase.mp hx).2 root eq)
  obtain ⟨v, v0, vc, vi, ei, mem⟩ := supply _ (E.image (tint c f))
    (card_image_le.trans ((card_le_card (erase_subset ..)).trans nv))
    (card_image_le.trans ne) unocc l hl nl
  obtain ⟨g, agree, read⟩ := glue_maps hl cl inj fresh vc v0
  refine ⟨g, agree, ?_, ?_, ?_⟩
  · intro x hx
    rcases mem_union.mp hx with ho | hn
    · rw [agree _ ho]
      exact inside x ho
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hn
    rw [read i (mem_range.mp hi).le]
    exact (mem_sdiff.mp (mem i (mem_range.mp hi)).1).1
  · refine glue_injection vf agree vi (fun i hi => read i hi.le) ?_
    intro x hx i hi eq
    by_cases hx0 : x = a 0
    · rw [hx0, ← v0] at eq
      exact hx0.trans (congrArg a (vi (mem_range.mpr (by omega)) (mem_range.mpr hi) eq))
    exact ((mem_sdiff.mp (mem i hi).1).2
      (mem_image.mpr ⟨x, mem_erase.mpr ⟨hx0,hx⟩, eq⟩)).elim
  · refine glue_injection ef (tint_eq ends agree) ei ?_ ?_
    · intro i hi
      change c (g (a i)) (g (a (i+1))) = c (v i) (v (i+1))
      rw [read i hi.le, read (i+1) hi]
    · intro e he i hi eq
      exact ((mem i hi).2 (mem_image.mpr ⟨e,he,eq⟩)).elim

/-- Arbitrary prescribed images of the base graph, simultaneously retained. -/
theorem Bouquets.extend (p : Bouquets R D X E)
    (bound : D.card ≤ 2*R.card) (ends : ∀ e ∈ D, e.1 ∈ R ∧ e.2 ∈ R)
    {f : W → V} (inside : ∀ x ∈ R, f x ∈ S) (vf : Set.InjOn f ↑R)
    (ef : Set.InjOn (tint c f) ↑D) (supply : ∀ x ∈ R, RootSupply c S (f x) h)
    (size : X.card*2 ≤ h) :
    ∃ g : W → V, (∀ x ∈ R, g x = f x) ∧ (∀ x ∈ X, g x ∈ S) ∧
      Set.InjOn g ↑X ∧ Set.InjOn (tint c g) ↑E := by
  induction p with
  | start => exact ⟨f,fun _ _ => rfl,inside,vf,ef⟩
  | @add X E old l hl a cl inj root fresh ih =>
    have eq := petal_card hl inj (old.mono.1 root) fresh
    have nr : 0 < X.card := card_pos.mpr ⟨_,old.mono.1 root⟩
    obtain ⟨g,agree,loc,vg,eg⟩ := ih (by omega)
    obtain ⟨few,prev⟩ := old.info bound ends
    have good : RootSupply c S (g (a 0)) h := by
      rw [agree _ root]
      exact supply _ root
    obtain ⟨k,same,new,vk,ek⟩ := extend_petal hl cl inj (old.mono.1 root) fresh prev
      (by omega) (by omega) (by omega) loc vg eg good
    exact ⟨k,fun x hx => (same x (old.mono.1 hx)).trans (agree x hx),new,vk,ek⟩

theorem place_bouquets (p : Bouquets R D X E)
    (bound : D.card ≤ 2*R.card) (ends : ∀ e ∈ D, e.1 ∈ R ∧ e.2 ∈ R)
    (initial : Placed c T R D) (sub : T ⊆ S)
    (supply : ∀ v ∈ T, RootSupply c S v h) (size : X.card*2 ≤ h) :
    Placed c S X E := by
  obtain ⟨f,inside,vf,ef⟩ := initial
  obtain ⟨g,_,loc,vg,eg⟩ := p.extend bound ends (fun x hx => sub (inside x hx)) vf ef
    (fun x hx => supply _ (inside x hx)) size
  exact ⟨g,loc,vg,eg⟩

/-- Two simple cycles with a common vertex at index zero, with all
other labels disjoint. The labels and the two lengths are arbitrary. -/
theorem two_petals (hl : 3 ≤ l) (hm : 3 ≤ m)
    (ca : a l = a 0) (ia : Set.InjOn a ↑(range l))
    (cb : b m = b 0) (ib : Set.InjOn b ↑(range m))
    (same : b 0 = a 0) (meet : (range l).image a ∩ (range m).image b = {a 0}) :
    Bouquets {a 0} ∅ ((range l).image a ∪ (range m).image b)
      (ringEdges l a ∪ ringEdges m b) ∧
    Cyclic ((range l).image a ∪ (range m).image b) (ringEdges l a ∪ ringEdges m b) := by
  have a0 : 0 ∈ range l := mem_range.mpr (by omega)
  have b0 : 0 ∈ range m := mem_range.mpr (by omega)
  have base : Bouquets {a 0} ∅ {a 0} ∅ := .start
  have one : Bouquets {a 0} ∅ ((range l).image a) (ringEdges l a) := by
    have first := base.add hl a ca ia (mem_singleton_self _) (by
      intro i hi ne hx
      exact ne (ia (mem_range.mpr hi) a0 (mem_singleton.mp hx)))
    rw [union_eq_right.mpr (singleton_subset_iff.mpr (mem_image_of_mem a a0)),
      empty_union] at first
    exact first
  constructor
  · apply one.add hm b cb ib (mem_singleton.mpr same)
    intro i hi ne hx
    have eq : b i ∈ ({a 0} : Finset W) :=
      meet ▸ mem_inter.mpr ⟨hx,mem_image_of_mem _ (mem_range.mpr hi)⟩
    exact ne (ib (mem_range.mpr hi) b0 ((mem_singleton.mp eq).trans same.symm))
  · exact ⟨_, hl, a, ca, ia, fun i hi =>
      ⟨mem_union_left _ (mem_image_of_mem a (mem_range.mpr hi)),
        mem_union_left _ (mem_image_of_mem _ (mem_range.mpr hi))⟩⟩

/-- Two petals on an arbitrary base, e.g. the two ends of a path.
The base can contain extra vertices and edges. -/
theorem separated_petals (hl : 3 ≤ l) (hm : 3 ≤ m)
    (ca : a l = a 0) (ia : Set.InjOn a ↑(range l))
    (cb : b m = b 0) (ib : Set.InjOn b ↑(range m))
    (sep : Disjoint ((range l).image a) ((range m).image b))
    (ra : a 0 ∈ R) (rb : b 0 ∈ R)
    (fa : ∀ i < l, i ≠ 0 → a i ∉ R) (fb : ∀ i < m, i ≠ 0 → b i ∉ R)
    (D : Finset (W × W)) :
    Bouquets R D (R ∪ ((range l).image a ∪ (range m).image b))
      (D ∪ (ringEdges l a ∪ ringEdges m b)) ∧
    Cyclic (R ∪ ((range l).image a ∪ (range m).image b))
      (D ∪ (ringEdges l a ∪ ringEdges m b)) := by
  have base : Bouquets R D R D := .start
  rw [← union_assoc, ← union_assoc]
  constructor
  · apply (base.add hl a ca ia ra fa).add hm b cb ib rb
    intro i hi ne hx
    rcases mem_union.mp hx with old | clash
    · exact fb i hi ne old
    · exact disjoint_left.mp sep clash (mem_image_of_mem _ (mem_range.mpr hi))
  · exact ⟨_, hm, b, cb, ib, fun i hi =>
      ⟨mem_union_right _ (mem_image_of_mem b (mem_range.mpr hi)),
        mem_union_right _ (mem_image_of_mem _ (mem_range.mpr hi))⟩⟩

/-- Two disjoint cycles joined by the bridge from the first zero
vertex to the second. -/
theorem bridged_rings (hl : 3 ≤ l) (hm : 3 ≤ m)
    (ca : a l = a 0) (ia : Set.InjOn a ↑(range l))
    (cb : b m = b 0) (ib : Set.InjOn b ↑(range m))
    (sep : Disjoint ((range l).image a) ((range m).image b)) :
    Bouquets {a 0, b 0} {(a 0, b 0)} ((range l).image a ∪ (range m).image b)
      (insert (a 0, b 0) (ringEdges l a ∪ ringEdges m b)) ∧
    Cyclic ((range l).image a ∪ (range m).image b)
      (insert (a 0, b 0) (ringEdges l a ∪ ringEdges m b)) := by
  have a0 : 0 ∈ range l := mem_range.mpr (by omega)
  have b0 : 0 ∈ range m := mem_range.mpr (by omega)
  have ma := mem_image_of_mem a a0
  have mb := mem_image_of_mem b b0
  have sub : ({a 0,b 0} : Finset W) ⊆ (range l).image a ∪ (range m).image b :=
    insert_subset (mem_union_left _ ma) (singleton_subset_iff.mpr (mem_union_right _ mb))
  have fa : ∀ i < l, i ≠ 0 → a i ∉ ({a 0,b 0} : Finset W) := by
    intro i hi ne hx
    rcases mem_insert.mp hx with eq | eq
    · exact ne (ia (mem_range.mpr hi) a0 eq)
    · exact disjoint_left.mp sep (mem_image_of_mem a (mem_range.mpr hi))
        ((mem_singleton.mp eq).symm ▸ mb)
  have fb : ∀ i < m, i ≠ 0 → b i ∉ ({a 0,b 0} : Finset W) := by
    intro i hi ne hx
    rcases mem_insert.mp hx with eq | eq
    · exact disjoint_left.mp sep (eq.symm ▸ ma) (mem_image_of_mem b (mem_range.mpr hi))
    · exact ne (ib (mem_range.mpr hi) b0 (mem_singleton.mp eq))
  have both := separated_petals hl hm ca ia cb ib sep (by simp) (by simp) fa fb {(a 0,b 0)}
  have splice (Y : Finset (W × W)) : {(a 0,b 0)} ∪ Y = insert (a 0,b 0) Y := by
    ext e
    simp
  rwa [union_eq_right.mpr sub, splice] at both

end Rainbow
