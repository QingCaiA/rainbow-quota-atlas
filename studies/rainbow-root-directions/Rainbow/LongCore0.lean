import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/- Common module for both families of simp lemmas. -/

/- Basic.lean -/
section
open Finset
namespace Rainbow

variable {V C : Type*} [DecidableEq V] [DecidableEq C]

noncomputable def pairs (c : V → V → C) (S : Finset V) (B : Finset C) :=
  (S ×ˢ S).filter fun p => p.1 ≠ p.2 ∧ c p.1 p.2 ∈ B

noncomputable def mass (c : V → V → C) (S : Finset V) (B : Finset C) :=
  (pairs c S B).card

noncomputable def nbr (c : V → V → C) (S : Finset V) (B : Finset C) (x : V) :=
  S.filter fun y => x ≠ y ∧ c x y ∈ B

noncomputable def palette (c : V → V → C) (S : Finset V) (x : V) :=
  (S.erase x).image (c x)

structure Caps (c : V → V → C) (S : Finset V) (B : Finset C) (b A : ℕ) : Prop where
  sym : ∀ x y, c x y = c y x
  pos : 1 ≤ b
  sq : A ≤ b^2
  all : ∀ i, mass c S {i} ≤ 2*A
  small : ∀ i ∈ B, mass c S {i} ≤ 2*b

def RingIn (c : V → V → C) (S : Finset V) (F : Finset C) (l : ℕ) : Prop :=
  ∃ f : ℕ → V, f l = f 0 ∧ Set.InjOn f ↑(range l) ∧
    Set.InjOn (fun i => c (f i) (f (i+1))) ↑(range l) ∧
    ∀ i < l, f i ∈ S ∧ c (f i) (f (i+1)) ∉ F

noncomputable def core (c : V → V → C) (S : Finset V) (F : Finset C) (q : ℕ) :=
  S.filter fun x => q < (palette c S x \ F).card

noncomputable def cutOff (h : ℕ) := 100*h^4

noncomputable def bound (h b A n : ℕ) : ℝ :=
  ((cutOff h : ℝ) * b)^2 + 16 * (h:ℝ)^3 * A * (1 + Real.log n)

end Rainbow
end

/- Counts.lean -/
section
/-! Counts of oriented edges. Symmetry is used explicitly where both
orientations must contribute equally. -/

open Finset
namespace Rainbow

variable {V C : Type*} [DecidableEq V] [DecidableEq C]
variable {c : V → V → C} {S T X Y : Finset V} {B F : Finset C} {x y : V} {b A : ℕ}

@[simp] lemma mem_pairs :
    (x,y) ∈ pairs c S B ↔ x ∈ S ∧ y ∈ S ∧ x ≠ y ∧ c x y ∈ B := by
  simp [pairs, and_assoc]

@[simp] lemma mem_nbr :
    y ∈ nbr c S B x ↔ y ∈ S ∧ x ≠ y ∧ c x y ∈ B := by
  simp [nbr]

lemma mass_mono (hT : T ⊆ S) (hF : F ⊆ B) : mass c T F ≤ mass c S B := by
  apply card_le_card
  rintro ⟨x,y⟩ h
  obtain ⟨hx, hy, hn, hc⟩ := mem_pairs.mp h
  exact mem_pairs.mpr ⟨hT hx, hT hy, hn, hF hc⟩

lemma Caps.sub (H : Caps c S B b A) (hT : T ⊆ S) (hF : F ⊆ B) : Caps c T F b A :=
  ⟨H.sym, H.pos, H.sq, fun i => (mass_mono hT Subset.rfl).trans (H.all i),
    fun i hi => (mass_mono hT Subset.rfl).trans (H.small i (hF hi))⟩

lemma mass_sum (c : V → V → C) (S : Finset V) (B : Finset C) :
    mass c S B = ∑ i ∈ B, mass c S {i} := by
  symm
  simpa only [mass, pairs, mem_singleton, filter_filter] using
    sum_card_fiberwise_eq_card_filter
      ((S ×ˢ S).filter fun p => p.1 ≠ p.2) B (fun p => c p.1 p.2)

lemma mass_le (c : V → V → C) (S : Finset V) (B : Finset C) : mass c S B ≤ S.card^2 := by
  unfold mass pairs
  exact (card_filter_le _ _).trans (by rw [card_product, sq])

lemma mass_bound (c : V → V → C) (S : Finset V) (B : Finset C) (d : ℕ)
    (H : ∀ i ∈ B, mass c S {i} ≤ 2*d) : mass c S B ≤ B.card * (2*d) := by
  rw [mass_sum]
  exact (sum_le_sum H).trans (by simp)

private noncomputable def box (c : V → V → C) (X Y : Finset V) (B : Finset C) :=
  (X ×ˢ Y).filter fun p => p.1 ≠ p.2 ∧ c p.1 p.2 ∈ B

private lemma mem_box :
    (x,y) ∈ box c X Y B ↔ x ∈ X ∧ y ∈ Y ∧ x ≠ y ∧ c x y ∈ B := by
  simp [box, and_assoc]

private lemma box_rows (c : V → V → C) (X Y : Finset V) (B : Finset C) :
    (box c X Y B).card = ∑ x ∈ X, (nbr c Y B x).card := by
  simp only [box, nbr, card_eq_sum_ones, sum_filter, sum_product]

private lemma box_swap (hs : ∀ x y, c x y = c y x) (X Y : Finset V) (B : Finset C) :
    (box c X Y B).card = (box c Y X B).card := by
  apply card_bijective Prod.swap (Equiv.prodComm V V).bijective
  rintro ⟨x,y⟩
  simp only [Prod.swap_prod_mk, mem_box]
  rw [hs x y, ne_comm]
  exact and_left_comm

lemma mass_rows (c : V → V → C) (S : Finset V) (B : Finset C) :
    mass c S B = ∑ x ∈ S, (nbr c S B x).card := box_rows c S S B

lemma across (hs : ∀ x y, c x y = c y x) (hX : X ⊆ S) (hY : Y ⊆ S)
    (hd : Disjoint X Y) (B : Finset C) :
    2 * (∑ x ∈ X, (nbr c Y B x).card) ≤ mass c S B := by
  have h : Disjoint (box c X Y B) (box c Y X B) := by
    apply disjoint_left.mpr
    rintro ⟨x,y⟩ h₁ h₂
    exact disjoint_left.mp hd (mem_box.mp h₁).1 (mem_box.mp h₂).1
  rw [← box_rows, two_mul]
  calc
    _ = (box c X Y B ∪ box c Y X B).card := by
      rw [card_union_of_disjoint h, box_swap hs X Y B]
    _ ≤ mass c S B := by
      apply card_le_card
      rintro ⟨x,y⟩ hxy
      rcases mem_union.mp hxy with ha | ha
      · obtain ⟨hx,hy,hn,hc⟩ := mem_box.mp ha
        exact mem_pairs.mpr ⟨hX hx,hY hy,hn,hc⟩
      · obtain ⟨hx,hy,hn,hc⟩ := mem_box.mp ha
        exact mem_pairs.mpr ⟨hY hx,hX hy,hn,hc⟩

lemma degree_bound (hs : ∀ x y, c x y = c y x) {x : V} (hx : x ∈ S) {i : C}
    (hi : mass c S {i} ≤ 2*b) : (nbr c S {i} x).card ≤ b := by
  have h := (across hs (singleton_subset_iff.mpr hx) (erase_subset x S)
    (by simp) {i}).trans hi
  have he : nbr c (S.erase x) {i} x = nbr c S {i} x := by
    ext y
    simp only [mem_nbr, mem_erase]
    exact ⟨fun t => ⟨t.1.2,t.2⟩, fun t => ⟨⟨t.2.1.symm,t.1⟩,t.2⟩⟩
  rw [sum_singleton, he] at h
  omega


lemma mass_drop (hs : ∀ x y, c x y = c y x) (B : Finset C) (hT : T ⊆ S) :
    mass c S B ≤ mass c T B + 2 * ∑ x ∈ S \ T, (nbr c S B x).card := by
  have h : pairs c S B ⊆ pairs c T B ∪ (box c (S \ T) S B ∪ box c S (S \ T) B) := by
    rintro ⟨x,y⟩ hxy
    obtain ⟨hx,hy,hn,hc⟩ := mem_pairs.mp hxy
    by_cases hxt : x ∈ T
    · by_cases hyt : y ∈ T
      · exact mem_union_left _ (mem_pairs.mpr ⟨hxt,hyt,hn,hc⟩)
      · exact mem_union_right _ (mem_union_right _
          (mem_box.mpr ⟨hT hxt, mem_sdiff.mpr ⟨hy,hyt⟩,hn,hc⟩))
    · exact mem_union_right _ (mem_union_left _
        (mem_box.mpr ⟨mem_sdiff.mpr ⟨hx,hxt⟩,hy,hn,hc⟩))
  refine (card_le_card h).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  apply (card_union_le _ _).trans
  rw [box_swap hs S (S \ T) B, box_rows, two_mul]

lemma remove_loss (H : Caps c S B b A) (T : Finset V) (ht : T ⊆ S)
    (D : Finset V) (F : Finset C) :
    mass c T B ≤ mass c (T \ D) (B \ F) + 2*D.card*S.card + 2*F.card*b := by
  have hdeg : (∑ x ∈ T \ (T \ D), (nbr c T B x).card) ≤ D.card*S.card := by
    have hsub : T \ (T \ D) ⊆ D := by
      intro x hx
      obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hx
      by_contra h
      exact h₂ (mem_sdiff.mpr ⟨h₁,h⟩)
    calc
      _ ≤ ∑ _x ∈ T \ (T \ D), S.card := by
        exact sum_le_sum fun _ _ => (card_filter_le _ _).trans (card_le_card ht)
      _ = (T \ (T \ D)).card * S.card := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (card_le_card hsub)
  have hcol : mass c (T \ D) B ≤ mass c (T \ D) (B \ F) + 2*F.card*b := by
    have hsub : pairs c (T \ D) B ⊆ pairs c (T \ D) (B \ F) ∪ pairs c (T \ D) (B ∩ F) := by
      rintro ⟨x,y⟩ hxy
      obtain ⟨hx,hy,hn,hc⟩ := mem_pairs.mp hxy
      by_cases hf : c x y ∈ F
      · exact mem_union_right _ (mem_pairs.mpr ⟨hx,hy,hn,mem_inter.mpr ⟨hc,hf⟩⟩)
      · exact mem_union_left _ (mem_pairs.mpr ⟨hx,hy,hn,mem_sdiff.mpr ⟨hc,hf⟩⟩)
    refine (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
    have h' := H.sub (sdiff_subset (t := D) |>.trans ht) (show B ∩ F ⊆ B from inter_subset_left)
    apply (mass_bound c (T \ D) (B ∩ F) b h'.small).trans
    rw [← mul_assoc, mul_comm _ 2]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (card_le_card inter_subset_right))
  have hd := mass_drop H.sym B (show T \ D ⊆ T from sdiff_subset)
  rw [mul_assoc 2 D.card]
  omega

end Rainbow
end

/- Double.lean -/
section
/-! Account for small edges marked at both ends and orient the remainder
towards an endpoint where the edge colour is unmarked. -/

open Finset
namespace Rainbow

variable {V C : Type*} [DecidableEq V] [DecidableEq C]
variable {c : V → V → C} {S : Finset V} {B : Finset C}
variable {D : V → Finset C} {b A q : ℕ}

noncomputable def doubleMass (c : V → V → C) (S : Finset V) (B : Finset C)
    (D : V → Finset C) :=
  ((pairs c S B).filter fun e => c e.1 e.2 ∈ D e.1 ∧ c e.1 e.2 ∈ D e.2).card

noncomputable def targets (c : V → V → C) (S : Finset V) (B : Finset C)
    (D : V → Finset C) (v : V) :=
  (nbr c S B v).filter fun u => c v u ∉ D u

private lemma double_cost {n m e : ℕ} {a : ℕ} (hb : 1 ≤ b) (ns : n^2*a ≤ b^4)
    (h₁ : e ≤ m^2) (h₂ : e ≤ 2*a) : n*e ≤ 2*b^2*m := by
  rcases le_total (n*m) (b^2) with h | h
  · calc
      _ ≤ n*m^2 := Nat.mul_le_mul_left _ h₁
      _ = n*m*m := by ring
      _ ≤ b^2*m := Nat.mul_le_mul_right _ h
      _ ≤ _ := by rw [mul_assoc]; omega
  · have h' : n*a ≤ b^2*m := by
      refine Nat.le_of_mul_le_mul_left ?_ (show 0 < b^2 from pow_pos hb _)
      calc
        _ ≤ n*m*(n*a) := Nat.mul_le_mul_right _ h
        _ = n^2*a*m := by ring
        _ ≤ b^4*m := Nat.mul_le_mul_right _ ns
        _ = _ := by ring
    linarith only [h', Nat.mul_le_mul_left n h₂]

theorem double_bound (H : Caps c S B b A) (size : ∀ v, (D v).card ≤ q)
    {a : ℕ} (tiny : ∀ i ∈ B, mass c S {i} ≤ 2*a) (ns : S.card^2*a ≤ b^4) : doubleMass c S B D ≤ 4*q*b^2 := by
  by_cases hz : S.card = 0
  · simp [card_eq_zero.mp hz, doubleMass, pairs]
  let U := fun i : C => S.filter fun v => i ∈ D v
  have hU : (∑ i ∈ B, (U i).card) ≤ S.card*q := by
    calc
      _ = ∑ v ∈ S, (B.filter fun i => i ∈ D v).card := by
        simp only [U, card_eq_sum_ones, sum_filter]
        rw [sum_comm]
      _ ≤ ∑ _v ∈ S, q := by
        apply sum_le_sum
        intro v _
        exact (card_le_card fun _ hi => (mem_filter.mp hi).2).trans (size v)
      _ = _ := by simp
  let E := (pairs c S B).filter fun e => c e.1 e.2 ∈ D e.1 ∧ c e.1 e.2 ∈ D e.2
  have hE : (E : Set (V × V)).MapsTo (fun e => c e.1 e.2) B := by
    rintro ⟨x,y⟩ h
    exact (mem_pairs.mp (mem_filter.mp h).1).2.2.2
  have hmass : E.card ≤ ∑ i ∈ B, mass c (U i) {i} := by
    rw [card_eq_sum_card_fiberwise hE]
    apply sum_le_sum
    intro i _
    apply card_le_card
    rintro ⟨x,y⟩ h
    obtain ⟨hxy, hi⟩ := mem_filter.mp h
    obtain ⟨hp, hx, hy⟩ := mem_filter.mp hxy
    obtain ⟨xs, ys, ne, _⟩ := mem_pairs.mp hp
    subst i
    exact mem_pairs.mpr ⟨mem_filter.mpr ⟨xs,hx⟩, mem_filter.mpr ⟨ys,hy⟩, ne, mem_singleton_self _⟩
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.pos_of_ne_zero hz)
  calc
    _ ≤ S.card * ∑ i ∈ B, mass c (U i) {i} := Nat.mul_le_mul_left _ hmass
    _ ≤ ∑ i ∈ B, 2*b^2*(U i).card := by
      rw [mul_sum]
      apply sum_le_sum
      intro i hi
      exact double_cost H.pos ns (mass_le c (U i) {i})
        ((mass_mono (filter_subset _ S) Subset.rfl).trans (tiny i hi))
    _ ≤ 2*b^2*(S.card*q) := by rw [← mul_sum]; exact Nat.mul_le_mul_left _ hU
    _ = S.card * (2*q*b^2) := by ring
    _ ≤ _ := by gcongr; omega

theorem targets_cover (H : Caps c S B b A) (D : V → Finset C) :
    mass c S B ≤ doubleMass c S B D + 2*∑ v ∈ S, (targets c S B D v).card := by
  let E := (pairs c S B).filter fun e => c e.1 e.2 ∈ D e.1 ∧ c e.1 e.2 ∈ D e.2
  let L := (pairs c S B).filter fun e => c e.1 e.2 ∉ D e.1
  let R := (pairs c S B).filter fun e => c e.1 e.2 ∉ D e.2
  have hsub : pairs c S B ⊆ E ∪ (L ∪ R) := by
    rintro ⟨x,y⟩ h
    by_cases hx : c x y ∈ D x
    · by_cases hy : c x y ∈ D y
      · exact mem_union_left _ (mem_filter.mpr ⟨h,hx,hy⟩)
      · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨h,hy⟩))
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨h,hx⟩))
  have hswap : L.card = R.card := by
    apply card_bijective Prod.swap (Equiv.prodComm V V).bijective
    rintro ⟨x,y⟩
    simp only [L, R, mem_filter, mem_pairs, Prod.swap_prod_mk]
    rw [H.sym x y, ne_comm, and_left_comm (a := x ∈ S) (b := y ∈ S)]
  have hrows : R.card = ∑ v ∈ S, (targets c S B D v).card := by
    simp only [R, targets, pairs, nbr, card_eq_sum_ones, sum_filter, sum_product]
  apply (card_le_card hsub).trans
  apply (card_union_le _ _).trans
  apply Nat.add_le_add_left
  apply (card_union_le _ _).trans
  rw [hswap, hrows, two_mul]

end Rainbow
end

/- Cost.lean -/
section
open Finset
namespace Rainbow.Nested
variable {I J V C : Type*} {E : Finset I} {G : Finset J}
  {S : Finset V} {x : I → V} {y : J → V}
  {b d A m n q r t : ℕ}

def Few (U : Finset I) (P : I → Prop) (n : ℕ) :=
  ∃ T : Finset I, T.card ≤ n ∧ ∀ i ∈ U, P i → i ∈ T

lemma Few.add {P Q : I → Prop} (a : Few E P n) (b : Few E Q m) :
    Few E (fun i => P i ∨ Q i) (n+m) := by
  classical
  obtain ⟨X,h,x⟩ := a
  obtain ⟨Y,k,y⟩ := b
  exact ⟨X ∪ Y,(card_union_le _ _).trans (Nat.add_le_add h k),fun i hi p =>
    mem_union.mpr (p.imp (x i hi) (y i hi))⟩

lemma Few.imp {P Q : I → Prop} (a : Few E P n) (f : ∀ i ∈ E, Q i → P i) :
    Few E Q n := by
  obtain ⟨X,h,x⟩ := a
  exact ⟨X,h,fun i hi p => x i hi (f i hi p)⟩

lemma Few.bound {P : I → Prop} (a : Few E P n) (f : ∀ i ∈ E, P i) : E.card ≤ n := by
  obtain ⟨X,h,x⟩ := a
  exact (card_le_card fun i hi => x i hi (f i hi)).trans h

lemma Few.swap {P : I × J → Prop} (a : Few (E ×ˢ G) P n) :
    Few (G ×ˢ E) (fun p => P (p.2,p.1)) n := by
  classical
  obtain ⟨X,h,x⟩ := a
  refine ⟨X.image Prod.swap,card_image_le.trans h,?_⟩
  rintro ⟨i,j⟩ h p
  exact mem_image.mpr ⟨(j,i),x _ (mem_product.mpr (mem_product.mp h).symm) p,rfl⟩

lemma rows {P : I × J → Prop} (h : ∀ i ∈ E, Few G (fun j => P (i,j)) n) :
    Few (E ×ˢ G) P (E.card*n) := by
  classical
  let X := fun i => G.filter fun j => P (i,j)
  refine ⟨E.biUnion fun i => (X i).image (Prod.mk i),card_biUnion_le_card_mul _ _ _
    (fun i hi => card_image_le.trans ?_),?_⟩
  · obtain ⟨T,t,f⟩ := h i hi
    exact (card_le_card fun j hj => f _ (mem_filter.mp hj).1 (mem_filter.mp hj).2).trans t
  rintro ⟨i,j⟩ h p
  exact mem_biUnion.mpr ⟨i,(mem_product.mp h).1,mem_image_of_mem _ (mem_filter.mpr ⟨(mem_product.mp h).2,p⟩)⟩

variable [DecidableEq V] [DecidableEq C]
  {B : Finset C} {c : V → V → C}

structure MapCap (E : Finset I) (x : I → V) (S : Finset V) (d : ℕ) : Prop where
  sub : ∀ i ∈ E, x i ∈ S
  cap : ∀ v, (E.filter fun i => x i = v).card ≤ d

lemma MapCap.rest {T : Finset I} (h : MapCap E x S d) (l : T ⊆ E) : MapCap T x S d :=
  ⟨fun _ e => h.sub _ (l e),fun v => (card_le_card (filter_subset_filter _ l)).trans (h.cap v)⟩

lemma liftPairs (a : MapCap E x S d) (g : MapCap G y S d) (P : Finset (V × V)) :
    Few (E ×ˢ G) (fun z => (x z.1,y z.2) ∈ P) (P.card*(d*d)) := by
  classical
  let R := fun p : V × V => (E.filter fun i => x i = p.1) ×ˢ (G.filter fun i => y i = p.2)
  refine ⟨P.biUnion R,card_biUnion_le_card_mul _ _ _ (fun p _ => by
    rw [show R p = _ from rfl,card_product]; exact Nat.mul_le_mul (a.cap _) (g.cap _)),?_⟩
  rintro ⟨i,j⟩ h p
  exact mem_biUnion.mpr ⟨_,p,mem_product.mpr ⟨mem_filter.mpr ⟨(mem_product.mp h).1,rfl⟩,
    mem_filter.mpr ⟨(mem_product.mp h).2,rfl⟩⟩⟩

omit [DecidableEq V] in
lemma mentionsSum (F : I → Finset C) (size : ∀ i, (F i).card ≤ q) (E : Finset I) (P : Finset C) :
    (∑ j ∈ P, (E.filter fun i => j ∈ F i).card) ≤ E.card*q := by
  calc
    _ = ∑ i ∈ E, (P.filter fun j => j ∈ F i).card := by
      simp only [card_eq_sum_ones,sum_filter];rw [sum_comm]
    _ ≤ ∑ _i ∈ E, q := sum_le_sum fun i _ =>
      (card_le_card (show P.filter (fun j => j ∈ F i) ⊆ F i from
        fun _ hi => (mem_filter.mp hi).2)).trans (size i)
    _ = _ := by simp

/-- Lists on two different vertex populations. Rare colours are charged by
mentions on the right. Frequent ones are charged against their global cap. -/
lemma mutualCost (H : Caps c S B b A) (a : MapCap E x S d) (g : MapCap G y S d)
    (F : V → Finset C) (size : ∀ v, (F v).card ≤ q)
    (pos : 0 < t) (sq : 2*A*(d*d) ≤ t*r) :
    Few (E ×ˢ G) (fun z => x z.1 = y z.2 ∨
      c (x z.1) (y z.2) ∈ F (x z.1) ∧ c (x z.1) (y z.2) ∈ F (y z.2))
      (E.card*d + (G.card*(q*t) + E.card*q*r)) := by
  classical
  have diag : Few (E ×ˢ G) (fun z => x z.1 = y z.2) (E.card*d) :=
    rows fun i _ => ⟨_,g.cap (x i),fun _ h e => mem_filter.mpr ⟨h,e.symm⟩⟩
  let L := fun j => E.filter fun i => j ∈ F (x i)
  let P := (E.biUnion (fun i => F (x i))).filter fun j => t < (L j).card
  have ps : P.card*t ≤ E.card*q := by
    calc
      _ = ∑ _j ∈ P, t := by simp
      _ ≤ ∑ j ∈ P, (L j).card := sum_le_sum fun _ hj => (mem_filter.mp hj).2.le
      _ ≤ _ := mentionsSum _ (fun i => size (x i)) E P
  have high : Few (E ×ˢ G) (fun z => (x z.1,y z.2) ∈ pairs c S P) (E.card*q*r) := by
    obtain ⟨T,ht,k⟩ := liftPairs a g (pairs c S P)
    have bound : (pairs c S P).card ≤ P.card*(2*A) := mass_bound _ _ _ _ (fun i _ => H.all i)
    exact ⟨T,ht.trans (by linarith only [Nat.mul_le_mul_right (d*d) bound, Nat.mul_le_mul_left P.card sq,Nat.mul_le_mul_right r ps]),k⟩
  have low : Few (G ×ˢ E) (fun z => ∃ j ∈ F (y z.1), j ∉ P ∧ z.2 ∈ L j) (G.card*(q*t)) := by
    apply rows
    intro i _
    let R := F (y i) \ P
    refine ⟨R.biUnion L,(card_biUnion_le_card_mul _ _ t ?_).trans
      (Nat.mul_le_mul_right _ ((card_le_card sdiff_subset).trans (size _))),?_⟩
    · intro j hj
      by_contra! big
      obtain ⟨v,hv⟩ := card_pos.mp (pos.trans big)
      exact (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨mem_biUnion.mpr
        ⟨v,(mem_filter.mp hv).1,(mem_filter.mp hv).2⟩,big⟩)
    rintro l _ ⟨j,jf,jp,jl⟩
    exact mem_biUnion.mpr ⟨j,mem_sdiff.mpr ⟨jf,jp⟩,jl⟩
  apply (diag.add (low.swap.add high)).imp
  rintro ⟨i,j⟩ h (e|⟨fi,fj⟩)
  · exact .inl e
  obtain ⟨ie,jg⟩ := mem_product.mp h
  by_cases z : x i=y j
  · exact .inl z
  by_cases u : c (x i) (y j) ∈ P
  · exact .inr (.inr (mem_pairs.mpr ⟨a.sub i ie,g.sub j jg,z,u⟩))
  exact .inr (.inl ⟨_,fj,u,mem_filter.mpr ⟨ie,fi⟩⟩)
end Rainbow.Nested
end

/- Foundation.lean -/
section
/- From Rainbow/ObserverPair.lean -/
section
open Finset
namespace Rainbow.Nested
variable {I J V C : Type*} [DecidableEq V] [DecidableEq C]
  {E : Finset I} {G : Finset J} {x y : I → V} {w : J → V}
  {S R : Finset V} {B : Finset C} {c : V → V → C} {b A d q L : ℕ}

lemma byRow {P : I × I → Prop} (cost : Few (E ×ˢ E) P (L*L)) (large : L < E.card) :
    ∃ i ∈ E, Few E (fun j => P (i,j)) L := by
  classical
  obtain ⟨T,ht,cov⟩ := cost
  by_contra! bad
  have h (i) (hi : i ∈ E) : L < (E.filter fun j => (i,j) ∈ T).card := by
    by_contra! no
    exact bad i hi ⟨_,no,fun j hj p => mem_filter.mpr ⟨hj,cov _ (mem_product.mpr ⟨hi,hj⟩) p⟩⟩
  have s := sum_le_sum (s:=E) fun i hi => (h i hi).le
  rw [sum_const,smul_eq_mul] at s
  have le : (∑ i ∈ E, (E.filter fun j => (i,j) ∈ T).card) ≤ T.card := by
    have a : ((E ×ˢ E).filter fun p => p ∈ T) ⊆ T := fun _ e => (mem_filter.mp e).2
    simpa only [card_filter,sum_product] using card_le_card a
  by_cases pos : L=0
  · subst L
    obtain ⟨i,hi⟩ := card_pos.mp large
    linarith [h i hi,single_le_sum (f:=fun i => (E.filter fun j => (i,j) ∈ T).card)
      (fun _ _ => Nat.zero_le _) hi]
  exact (not_lt_of_ge (s.trans (le.trans ht))) (Nat.mul_lt_mul_of_pos_right large (by omega))

lemma Few.weaken {P : I → Prop} {m n : ℕ} (f : Few E P m) (l : m ≤ n) : Few E P n := by
  obtain ⟨T,t,h⟩ := f
  exact ⟨T,t.trans l,h⟩
end Rainbow.Nested

end

/- From Rainbow/Align.lean -/
section
open Finset
namespace Rainbow.Nested
variable {I V C : Type*} [DecidableEq V] [DecidableEq C]
  {E : Finset I} {x y : I → V} {S R : Finset V} {B : Finset C}
  {c : V → V → C} {F : V → Finset C} {b A d q L : ℕ}

def Hit (c : V → V → C) (F : V → Finset C) (w x : V) :=
  w = x ∨ c w x ∈ F w

lemma repeatCost (H : Caps c S B b A) (a : MapCap E x S d) (g : MapCap E y S d)
    (inj : Set.InjOn (fun i => (x i,y i)) ↑E) (u : V) (_hu : u ∈ S)
    (row : (nbr c S B u).card ≤ d) :
    Few E (fun i => u ≠ x i ∧ x i ≠ y i ∧ c u (x i) ∈ B ∧ c (x i) (y i) = c u (x i)) (d*b) := by
  classical
  let N := nbr c S B u
  let P := N.biUnion fun v => (nbr c S {c u v} v).image (Prod.mk v)
  have cost : P.card ≤ d*b := (card_biUnion_le_card_mul _ _ b fun v hv =>
    card_image_le.trans (degree_bound H.sym (mem_nbr.mp hv).1 (H.small _ (mem_nbr.mp hv).2.2))).trans
      (Nat.mul_le_mul_right _ row)
  let G := E.filter fun i => (x i,y i) ∈ P
  refine ⟨G,?_,fun i e z => mem_filter.mpr ⟨e,mem_biUnion.mpr
    ⟨x i,mem_nbr.mpr ⟨a.sub _ e,z.1,z.2.2.1⟩,mem_image_of_mem _
      (mem_nbr.mpr ⟨g.sub _ e,z.2.1,mem_singleton.mpr z.2.2.2⟩)⟩⟩⟩
  exact (card_le_card_of_injOn (fun i => (x i,y i)) (fun _ e => (mem_filter.mp e).2)
    (inj.mono (filter_subset _ _))).trans cost

end Rainbow.Nested

end

/- From Rainbow/Windmill.lean -/
section
open Finset
namespace Rainbow
variable {V C : Type*}
structure Blade (c : V → V → C) (S : Finset V) (v : V) (p : V × V) : Prop where
  left : p.1 ∈ S
  right : p.2 ∈ S
  vl : v ≠ p.1
  vr : v ≠ p.2
  lr : p.1 ≠ p.2
  spokes : c v p.1 ≠ c v p.2
  first : c v p.1 ≠ c p.1 p.2
  second : c v p.2 ≠ c p.1 p.2
end Rainbow

end

/- From Rainbow/ListBound.lean -/
section
/-!
# Short colour lists with exceptional pairs

An ordinary pair has its colour on both endpoint lists. For a colour
listed at m vertices we count at most 2bm ordered pairs, using both the
global cap and the number of available endpoints. Each exceptional pair
is charged to a vertex which lists the other endpoint as exceptional.
-/

open Finset
namespace Rainbow
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T : Finset V} {c : V → V → C} {B : Finset C} {b A q d : ℕ}

theorem sparse_lists (H : Caps c S B b A) (sub : T ⊆ S)
    (L : V → Finset C) (E : V → Finset V)
    (size : ∀ y ∈ T, (L y).card ≤ q) (few : ∀ y ∈ T, (E y).card ≤ d)
    (hit : ∀ y ∈ T, ∀ z ∈ T, y ≠ z → z ∉ E y → y ∉ E z → c y z ∈ L y) :
    T.card ≤ 1 + 2*d + 2*q*b := by
  by_cases hz : T.card = 0
  · omega
  let I := T.biUnion L
  let U := fun i : C => T.filter fun y => i ∈ L y
  let P := I.biUnion fun i => pairs c (U i) {i}
  let X := T.biUnion fun y => (E y).image (Prod.mk y)
  let D := T.image fun y => (y,y)
  have listed : (∑ i ∈ I, (U i).card) ≤ T.card*q := by
    calc
      _ = ∑ y ∈ T, (I.filter fun i => i ∈ L y).card := by
        simp only [U,card_eq_sum_ones,sum_filter]
        rw [sum_comm]
      _ ≤ ∑ _y ∈ T, q := by
        apply sum_le_sum
        intro y hy
        exact (card_le_card fun _ hi => (mem_filter.mp hi).2).trans (size y hy)
      _ = _ := by simp
  have ordinary : P.card ≤ 2*b*(T.card*q) := by
    calc
      _ ≤ ∑ i ∈ I, mass c (U i) {i} := card_biUnion_le
      _ ≤ ∑ i ∈ I, 2*b*(U i).card := by
        apply sum_le_sum
        intro i _
        rcases le_total (U i).card b with h|h
        · nlinarith only [mass_le c (U i) {i}, Nat.mul_le_mul_right (U i).card h,
            Nat.zero_le (b*(U i).card)]
        · have cap := (H.sub ((filter_subset _ T).trans sub : U i ⊆ S) Subset.rfl).all i
          nlinarith only [cap,H.sq,Nat.mul_le_mul_left b h]
      _ ≤ _ := by rw [← mul_sum]; exact Nat.mul_le_mul_left _ listed
  have exceptional : X.card ≤ T.card*d :=
    card_biUnion_le_card_mul T _ d fun y hy => card_image_le.trans (few y hy)
  have cover : T ×ˢ T ⊆ D ∪ (X ∪ X.image Prod.swap) ∪ P := by
    rintro ⟨y,z⟩ hyz
    obtain ⟨hy,hz⟩ := mem_product.mp hyz
    by_cases eq : y = z
    · subst z
      exact mem_union_left _ (mem_union_left _ (mem_image_of_mem _ hy))
    by_cases yz : z ∈ E y
    · exact mem_union_left _ (mem_union_right _ (mem_union_left _
        (mem_biUnion.mpr ⟨y,hy,mem_image_of_mem _ yz⟩)))
    by_cases zy : y ∈ E z
    · have h : (z,y) ∈ X := mem_biUnion.mpr ⟨z,hz,mem_image_of_mem _ zy⟩
      exact mem_union_left _ (mem_union_right _ (mem_union_right _
        (mem_image.mpr ⟨(z,y),h,rfl⟩)))
    have a := hit y hy z hz eq yz zy
    have e : c y z ∈ L z := by rw [H.sym y z]; exact hit z hz y hy (Ne.symm eq) zy yz
    exact mem_union_right _ (mem_biUnion.mpr ⟨c y z,mem_biUnion.mpr ⟨y,hy,a⟩,
      mem_pairs.mpr ⟨mem_filter.mpr ⟨hy,a⟩,mem_filter.mpr ⟨hz,e⟩,eq,mem_singleton_self _⟩⟩)
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.pos_of_ne_zero hz)
  calc
    T.card*T.card = (T ×ˢ T).card := (card_product _ _).symm
    _ ≤ _ := card_le_card cover
    _ ≤ T.card + (T.card*d + T.card*d) + 2*b*(T.card*q) := by
      apply (card_union_le _ _).trans
      refine Nat.add_le_add ?_ ordinary
      apply (card_union_le _ _).trans
      refine Nat.add_le_add card_image_le ?_
      exact (card_union_le _ _).trans
        (Nat.add_le_add exceptional (card_image_le.trans exceptional))
    _ = T.card * (1 + 2*d + 2*q*b) := by ring

end Rainbow

end

/- From Rainbow/Connect.lean -/
section
open Finset
namespace Rainbow
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T Y U : Finset V} {c : V → V → C} {B : Finset C} {b A h : ℕ} {v w : V}

noncomputable def bridgeRate (h : ℕ) : ℕ := 5*h*h + 6*h + 12

/-- Robust two-step completion through a specified set of intermediate vertices. -/
def FinishAt (c : V → V → C) (T : Finset V) (w : V) (h : ℕ) (y : V) : Prop :=
  ∀ (U : Finset V) (F : Finset C), U.card ≤ h → F.card ≤ h →
    ∃ x ∈ T, x ∉ U ∧ c y x ∉ F ∧ c w x ∉ F ∧ c y x ≠ c w x

private lemma bridge_list (H : Caps c S B b A) (hw : w ∈ S) (F : Finset C)
    (few : F.card ≤ h) : (nbr c S (B ∩ F) w).card ≤ h*b := by
  let g := fun i => nbr c S {i} w
  have sub : nbr c S (B ∩ F) w ⊆ (B ∩ F).biUnion g := by
    intro x hx
    obtain ⟨hs,ne,hi⟩ := mem_nbr.mp hx
    exact mem_biUnion.mpr ⟨_,hi,mem_nbr.mpr ⟨hs,ne,mem_singleton_self _⟩⟩
  apply (card_le_card sub).trans
  exact (card_biUnion_le_card_mul _ g _ (fun i hi =>
    degree_bound H.sym hw (H.small i (mem_inter.mp hi).1))).trans
    (Nat.mul_le_mul_right _ ((card_le_card inter_subset_right).trans few))

lemma bridge_bad (H : Caps c S B b A) (hw : w ∈ S)
    (sub : Y ⊆ nbr c S B w)
    (bad : ∀ y ∈ Y, ¬ FinishAt c (nbr c S B w) w h y) :
    Y.card ≤ 1 + 2*(h + h*b + b) + 2*h*b := by
  have block (y : V) : ∃ (U : Finset V) (F : Finset C),
      U.card ≤ h ∧ F.card ≤ h ∧ (y ∈ Y → ∀ x ∈ nbr c S B w, x ∉ U →
        c w x ∉ F → c y x ≠ c w x → c y x ∈ F) := by
    by_cases hy : y ∈ Y
    · have nope := bad y hy
      unfold FinishAt at nope
      push_neg at nope
      obtain ⟨U,F,hu,hf,fail⟩ := nope
      refine ⟨U,F,hu,hf,fun _ x hx out free ne => ?_⟩
      by_contra unused
      exact ne (fail x hx out unused free)
    · exact ⟨∅,∅,by simp,by simp,fun e => (hy e).elim⟩
  choose U F hit using block
  let E := fun y => U y ∪ nbr c S (B ∩ F y) w ∪ nbr c S {c w y} y
  have incl : Y ⊆ S := fun _ hy => (mem_nbr.mp (sub hy)).1
  refine sparse_lists H incl F E (fun y _ => (hit y).2.1) ?_ ?_
  · intro y hy
    exact (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
      (Nat.add_le_add (hit y).1 (bridge_list H hw _ (hit y).2.1)))
      (degree_bound H.sym (incl hy) (H.small _ (mem_nbr.mp (sub hy)).2.2)))
  · intro y hy z hz ne yz zy
    obtain ⟨zs,wz,col⟩ := mem_nbr.mp (sub hz)
    apply (hit y).2.2 hy z (sub hz)
    · exact fun e => yz (mem_union_left _ (mem_union_left _ e))
    · exact fun e => yz (mem_union_left _ (mem_union_right _
        (mem_nbr.mpr ⟨zs,wz,mem_inter.mpr ⟨col,e⟩⟩)))
    · exact fun e => zy (mem_union_right _ (mem_nbr.mpr
        ⟨incl hy,ne.symm,mem_singleton.mpr ((H.sym z y).trans e)⟩))

end Rainbow

end

/- From Rainbow/Joints.lean -/
section
open Finset
namespace Rainbow.Nested
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {c : V → V → C} {S R : Finset V} {v w y z : V} {D : Finset C}

def Avoid (c : V → V → C) (y v z : V) (F : Finset C) :=
  c y v ∉ F ∧ c y z ∉ F ∧ c v z ∉ F

end Rainbow.Nested

end

/- From Rainbow/Fork.lean -/
section
open Finset
namespace Rainbow.ChainRate
variable {C : Type*} [DecidableEq C]
lemma three_colours (a b d : C) : ({a,b,d} : Finset C).card ≤ 3 :=
  (card_insert_le _ _).trans (by have := card_insert_le b ({d} : Finset C); rw [card_singleton] at this; omega)
end Rainbow.ChainRate

end
end

/- Problem.lean -/
section
/- From Rainbow/AnyBudget.lean -/
section
/-! Every valid distribution is realised by at least one symmetric colouring
if we impose no restriction on rainbow subgraphs. -/

namespace Rainbow
open Finset

theorem assignEdges {V C : Type*} [DecidableEq V] [DecidableEq C]
    (d : C) (w : C → ℕ) (I : Finset C) (S : Finset V) (hs : (∑ i ∈ I, w i) = S.card) :
    ∃ f : V → C, ∀ i, (S.filter fun x => f x = i).card = if i ∈ I then w i else 0 := by
  induction I using Finset.induction_on generalizing S with
  | empty =>
    have : S = ∅ := card_eq_zero.mp (by simpa using hs.symm)
    exact ⟨fun _ => d, by simp [this]⟩
  | @insert i I hi ih =>
    rw [sum_insert hi] at hs
    obtain ⟨T,sub,ht⟩ := exists_subset_card_eq (show w i ≤ S.card by omega)
    obtain ⟨f,hf⟩ := ih (S \ T) (by rw [card_sdiff sub]; omega)
    refine ⟨fun x => if x ∈ T then i else f x, ?_⟩
    intro j
    rw [← sdiff_union_of_subset sub,filter_union,
      card_union_of_disjoint (Disjoint.mono (filter_subset _ _) (filter_subset _ _) sdiff_disjoint)]
    have hr : (S \ T).filter (fun x => (if x ∈ T then i else f x) = j) =
        (S \ T).filter (fun x => f x = j) := by
      apply filter_congr
      intro x hx
      rw [if_neg (mem_sdiff.mp hx).2]
    have hl : T.filter (fun x => (if x ∈ T then i else f x) = j) =
        T.filter (fun _ => i = j) := by
      apply filter_congr
      intro x hx
      rw [if_pos hx]
    rw [hr,hl,hf]
    by_cases h : i = j
    · subst j
      simp [hi,ht]
    · simp [h,Ne.symm h]

theorem upper_half {V : Type*} [LinearOrder V] (P : Finset (V × V))
    (h : ∀ x y, (x,y) ∈ P → (y,x) ∈ P ∧ x ≠ y) :
    P.card = 2 * (P.filter (fun p => p.1 < p.2)).card := by
  let A := P.filter fun p => p.1 < p.2
  let B := P.filter fun p => p.2 < p.1
  have eq : A ∪ B = P := by
    ext ⟨x,y⟩
    simp only [A,B,mem_union,mem_filter]
    exact ⟨fun e => e.elim And.left And.left,fun e =>
      (lt_or_gt_of_ne (h x y e).2).imp (And.intro e) (And.intro e)⟩
  have dj : Disjoint A B := by
    apply disjoint_left.mpr
    exact fun _ a b => lt_asymm (mem_filter.mp a).2 (mem_filter.mp b).2
  have ab : A.card = B.card := by
    apply card_bijective Prod.swap (Equiv.prodComm V V).bijective
    rintro ⟨x,y⟩
    simp only [A,B,mem_filter,Prod.swap_prod_mk]
    exact ⟨fun a => ⟨(h _ _ a.1).1,a.2⟩,fun a => ⟨(h _ _ a.1).1,a.2⟩⟩
  have hc := card_union_of_disjoint dj
  rw [eq,← ab,← two_mul] at hc
  exact hc


theorem any_budget {k n : ℕ} (hk : 1 ≤ k) (w : Fin k → ℕ) (ws : (∑ i, w i) = n.choose 2) :
    ∃ c : Fin n → Fin n → Fin k, (∀ x y, c x y = c y x) ∧
      (∀ i, mass c univ {i} = 2*w i) := by
  let P := (univ : Finset (Fin n)).offDiag
  let U := P.filter fun p => p.1 < p.2
  have count : U.card = n.choose 2 := by
    have ht : P.card = 2*U.card := upper_half P (by
      intro x y he
      have hn := (mem_offDiag.mp he).2.2
      exact ⟨mem_offDiag.mpr ⟨mem_univ _,mem_univ _,hn.symm⟩,hn⟩)
    unfold P at ht
    rw [offDiag_card,card_univ,Fintype.card_fin] at ht
    rw [Nat.choose_two_right,Nat.mul_sub, mul_one, ht, Nat.mul_div_cancel_left _ (by decide)]
  obtain ⟨f,hf⟩ := assignEdges (V := Fin n × Fin n) ⟨0,hk⟩ w univ U (ws.trans count.symm)
  let c : Fin n → Fin n → Fin k := fun x y => f (min x y, max x y)
  have sym (x y : Fin n) : c x y = c y x := by unfold c; rw [min_comm,max_comm]
  refine ⟨c,sym,fun i => ?_⟩
  have h : ∀ x y, (x,y) ∈ pairs c univ {i} → (y,x) ∈ pairs c univ {i} ∧ x ≠ y := by
    intro x y he
    obtain ⟨hx,hy,hn,hc⟩ := mem_pairs.mp he
    exact ⟨mem_pairs.mpr ⟨hy,hx,hn.symm,by rwa [sym]⟩,hn⟩
  have he : (pairs c univ {i}).filter (fun p => p.1 < p.2) = U.filter (fun p => f p = i) := by
    ext ⟨x,y⟩
    by_cases hxy : x < y
    · simp [U,P,c,hxy,min_eq_left hxy.le,max_eq_right hxy.le]
    · simp [U,P,hxy]
  rw [mass,upper_half _ h,he,hf,if_pos (mem_univ i)]

end Rainbow

end

/- From Rainbow/Graph.lean -/
section
namespace Rainbow.Graph
open Filter Finset
variable {W V C : Type*} {X : Finset W} {G : W → W → Prop} {E : Finset (W × W)}
    {c : V → V → C}

def Copy (c : V → V → C) (X : Finset W) (G : W → W → Prop) : Prop :=
  ∃ f : W → V, Set.InjOn f ↑X ∧
    ∀ x ∈ X, ∀ y ∈ X, G x y → ∀ u ∈ X, ∀ v ∈ X, G u v →
      c (f x) (f y) = c (f u) (f v) → (x=u ∧ y=v) ∨ (x=v ∧ y=u)

def Universal (X : Finset W) (G : W → W → Prop) (k N : ℕ) : Prop :=
  ∀ n ≥ N, ∀ w : Fin k → ℕ, (∑ i, w i) = n.choose 2 →
    ∃ c : Fin n → Fin n → Fin k, (∀ x y, c x y = c y x) ∧
      (∀ i, mass c univ {i} = 2*w i) ∧ ¬ Copy c X G

end Rainbow.Graph

end

/- From Rainbow/Simultaneous.lean -/
section
namespace Rainbow
open Filter Finset

def Matches {k n : ℕ} (w : Fin k → ℕ) (c : Fin n → Fin n → Fin k) : Prop :=
  (∀ x y, c x y = c y x) ∧ ∀ i, mass c univ {i} = 2*w i
end Rainbow

end

/- From Rainbow/Separation.lean -/
section
namespace Rainbow.ChainRate
def loose (m x y : ℕ) : Prop :=
  x ≠ y ∧ ∃ i < m, 2*i ≤ x ∧ x ≤ 2*i+2 ∧ 2*i ≤ y ∧ y ≤ 2*i+2
end Rainbow.ChainRate

end
end

/- ReserveGroups.lean -/
section
open Finset
namespace Rainbow.Long
variable {k n m s : ℕ}

def Separated {C : Type*} (s : ℕ) (B : ℕ → Finset C) :=
  ∀ i j, i < j → j < s → Disjoint (B i) (B j)

lemma places (a : ℕ → ℕ) (h : s*m ≤ k) (cap : ∀ j < s, a j ≤ k) :
    ∃ (I : Finset (Fin k)) (w : Fin k → ℕ) (B : ℕ → Finset (Fin k)),
      I.card = s*m ∧ (∀ l ∈ I, w l ≤ k) ∧ Separated s B ∧
      ∀ j < s, B j ⊆ I ∧ (B j).card = m ∧ ∀ l ∈ B j, w l = a j := by
  induction s with
  | zero => exact ⟨∅,fun _ => 0,fun _ => ∅,by simp [Separated]⟩
  | succ s ih =>
    rw [Nat.succ_mul] at h
    obtain ⟨I,w,B,size,small,apart,groups⟩ :=
      ih (by omega) (fun j hj => cap j (by omega))
    obtain ⟨D,ds,dc⟩ := exists_subset_card_eq (s:=Iᶜ) (n:=m)
      (by rw [card_compl,Fintype.card_fin,size];omega)
    have d : Disjoint I D := disjoint_left.mpr fun _ hi hd => mem_compl.mp (ds hd) hi
    let G := fun j => if j=s then D else B j
    refine ⟨I ∪ D,fun l => if l ∈ D then a s else w l,G,?_,?_,?_,?_⟩
    · rw [card_union_of_disjoint d,size,dc,Nat.succ_mul]
    · intro l hl
      dsimp only
      split
      · exact cap s (by omega)
      rename_i ld
      exact small l ((mem_union.mp hl).resolve_right ld)
    · intro i j lt le
      have si : i < s := by omega
      simp only [G,if_neg si.ne]
      split
      · exact Disjoint.mono_left (groups i si).1 d
      exact apart i j lt (by omega)
    intro j hj
    by_cases e : j=s
    · subst j
      simp only [G,if_true]
      exact ⟨subset_union_right,dc,fun l hl => if_pos hl⟩
    obtain ⟨bi,bc,bw⟩ := groups j (by omega)
    simp only [G,if_neg e]
    exact ⟨bi.trans subset_union_left,bc,fun l hl =>
      (if_neg (disjoint_left.mp d (bi hl))).trans (bw l hl)⟩

theorem fundAll (a : ℕ → ℕ) (hk : 1 ≤ k) (hn : 2*k ≤ n)
    (h : 2*(s*m) ≤ k) (cap : ∀ j < s, a j ≤ k) :
    ∃ (e : Fin k → ℕ) (B : ℕ → Finset (Fin k)),
      (∑ i, e i) = n.choose 2 ∧ (∀ i, e i ≤ n^2/k+1) ∧ Separated s B ∧
      ∀ j < s, (B j).card = m ∧ ∀ l ∈ B j, e l = a j := by
  obtain ⟨I,w,B,len,small,sep,g⟩ := places (m:=m) a (by omega) cap
  let E := n.choose 2 - ∑ i ∈ I, w i
  let q := k-s*m
  have hq : 0 < q := by unfold q;omega
  have hqk : k ≤ 2*q := by unfold q;omega
  have hC : Iᶜ.card = q := by rw [card_compl,Fintype.card_fin,len]
  obtain ⟨S,hS,hcard⟩ := exists_subset_card_eq (s:=Iᶜ) (n:=E%q)
    (by rw [hC];exact (Nat.mod_lt _ hq).le)
  have affordable : (∑ i ∈ I, w i) ≤ n.choose 2 := by
    apply (sum_le_sum small).trans
    rw [sum_const,smul_eq_mul,len,Nat.choose_two_right,Nat.le_div_iff_mul_le (by decide : 0 < 2),
      mul_right_comm]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hsmall : k ≤ n^2/k := by
    rw [Nat.le_div_iff_mul_le hk, sq]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hlarge : E/q ≤ n^2/k := by
    rw [Nat.le_div_iff_mul_le hk]
    calc
      _ ≤ (E/q)*(2*q) := Nat.mul_le_mul_left _ hqk
      _ = 2*(q*(E/q)) := by ring
      _ ≤ 2*E := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
      _ ≤ 2*(n*(n-1)/2) := by
        rw [← Nat.choose_two_right]
        exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ ≤ n*(n-1) := Nat.mul_div_le _ _
      _ ≤ n^2 := by rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  let e := fun i => if i ∈ I then w i else E/q + if i ∈ S then 1 else 0
  have old (i) (hi : i ∈ I) : e i = w i := if_pos hi
  have hrest : (∑ i ∈ Iᶜ, e i) = E := by
    calc
      _ = ∑ i ∈ Iᶜ, (E/q + if i ∈ S then 1 else 0) := by
        exact sum_congr rfl fun _ hi => if_neg (mem_compl.mp hi)
      _ = q*(E/q) + E%q := by
        rw [sum_add_distrib, sum_ite_mem, inter_eq_right.mpr hS]
        simp [hC, hcard]
      _ = E := Nat.div_add_mod _ _
  refine ⟨e,B,?_,?_,sep,?_⟩
  · rw [← sum_add_sum_compl I,sum_congr rfl old,hrest]
    exact Nat.add_sub_of_le affordable
  · intro i
    dsimp [e]
    split
    · rename_i hi
      exact (small _ hi).trans (hsmall.trans (Nat.le_succ _))
    split <;> omega
  intro j hj
  obtain ⟨sub,l,t⟩ := g j hj
  exact ⟨l,fun i hi => (old i (sub hi)).trans (t _ hi)⟩

end Rainbow.Long
end

/- Reserves.lean -/
section
/- From Rainbow/UpperPlan.lean -/
section
namespace Rainbow

/-- The counts of a colouring built entirely by monochromatic binary cuts. -/
inductive Plan {k : ℕ} : ℕ → (Fin k → ℕ) → Prop
  | single {n : ℕ} (h : n ≤ 1) : Plan n 0
  | join {a b : ℕ} {f g : Fin k → ℕ} (i : Fin k) :
      Plan a f → Plan b g → Plan (a+b) (fun j => f j + g j + if j=i then a*b else 0)

end Rainbow

end

/- From Rainbow/UpperCuts.lean -/
section
/-! Arithmetic of monochromatic cuts. A pool only records a predicate on its
budget, so the order in which its constituent cliques will be filled is free. -/

namespace Rainbow.Cuts
open Finset
variable {k : ℕ}
abbrev Money (k : ℕ) := Fin k → ℕ
abbrev Pool (k : ℕ) := Money k → Prop
noncomputable abbrev edges (n : ℕ) := n.choose 2

def add (n : ℕ) (P : Pool k) (e : Money k) : Prop :=
  ∃ f g, Plan n f ∧ P g ∧ ∀ i, e i = f i + g i

noncomputable def many (m n : ℕ) (P : Pool k) : Pool k :=
  Nat.rec (motive := fun _ => Pool k) P (fun _ Q => add n Q) m

def emptyPool : Pool k := fun e => e = 0
def ready (P : Pool k) (C : ℕ) : Prop := ∀ e, (∑ i, e i) = C → P e

noncomputable def spend (e : Money k) (i : Fin k) (d : ℕ) : Money k :=
  fun j => e j - if j = i then d else 0

theorem refund {e : Money k} {i d} (h : d ≤ e i) (j : Fin k) :
    spend e i d j + (if j = i then d else 0) = e j := by
  unfold spend
  split
  · subst j
    exact Nat.sub_add_cancel h
  · simp

theorem spent {e : Money k} {i d} (h : d ≤ e i) :
    (∑ j, spend e i d j) + d = ∑ j, e j := by
  conv_rhs => arg 2; ext j; rw [← refund h j]
  simp [sum_add_distrib,Finset.sum_ite_eq']

theorem afford {e : Money k} {d : ℕ} (h : k*d < ∑ i, e i) :
    ∃ i, d+1 ≤ e i := by
  by_contra! hh
  have hle : (∑ i, e i) ≤ ∑ _i : Fin k, d := sum_le_sum fun i _ => by have := hh i; omega
  simp at hle
  omega

theorem splitCut {e : Money k} {P : Pool k} {i a b} (h : a*b ≤ e i)
    (p : add a (add b P) (spend e i (a*b))) : add (a+b) P e := by
  obtain ⟨f,g,hf,⟨u,v,hu,hv,hh⟩,he⟩ := p
  refine ⟨_,v,Plan.join i hf hu,hv,fun j => ?_⟩
  have := refund h j
  rw [he,hh] at this
  omega

theorem star {e : Money k} {P : Pool k} {i a} (h : a ≤ e i)
    (p : add a P (spend e i a)) : add (a+1) P e := by
  obtain ⟨f,g,hf,hg,he⟩ := p
  refine ⟨_,g,Plan.join i hf (.single (show 1 ≤ 1 by decide)),hg,fun j => ?_⟩
  have := refund h j
  rw [he] at this
  simp only [Pi.zero_apply,add_zero,mul_one]
  omega

theorem pull {a b : ℕ} {P : Pool k} {e : Money k}
    (p : add a (add b P) e) : add b (add a P) e := by
  obtain ⟨f,g,hf,⟨u,v,hu,hv,hh⟩,he⟩ := p
  exact ⟨u,fun j => f j + v j,hu,⟨f,v,hf,hv,fun _ => rfl⟩,
    fun j => by rw [he,hh]; dsimp; omega⟩

theorem pullMany {m a b : ℕ} {P : Pool k} {e : Money k}
    (p : many m a (add b P) e) : add b (many m a P) e := by
  induction m generalizing e with
  | zero => exact p
  | succ m ih =>
    obtain ⟨f,g,hf,hg,he⟩ := p
    exact pull ⟨f,g,hf,ih hg,he⟩

theorem base {P : Pool k} {e : Money k} {a} (ha : a ≤ 1) (p : P e) : add a P e :=
  ⟨0,e,.single ha,p,fun _ => (zero_add _).symm⟩

theorem emptyReady : ready (emptyPool (k := k)) 0 := by
  intro e he
  exact funext fun i => Nat.eq_zero_of_le_zero (he ▸ single_le_sum (f := e) (fun i _ => Nat.zero_le _) (mem_univ i))

theorem manyZero (m : ℕ) : ready (many m 0 (emptyPool (k := k))) 0 := by
  induction m with
  | zero => exact emptyReady
  | succ m ih => exact fun e he => base (by decide) (ih e he)

theorem manyOne (m : ℕ) : ready (many m 1 (emptyPool (k := k))) 0 := by
  induction m with
  | zero => exact emptyReady
  | succ m ih => exact fun e he => base (by decide) (ih e he)

theorem stepEdges (n : ℕ) : edges (n+1) = edges n + n := by
  simp [edges,Nat.choose_succ_succ,add_comm]

theorem twice (n : ℕ) : 2*edges n + n = n*n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [stepEdges]; nlinarith

theorem cross (a b : ℕ) : edges (a+b) = edges a + edges b + a*b := by
  nlinarith [twice (a+b),twice a,twice b]

theorem least (n : ℕ) : n ≤ edges n + 1 := by
  cases n with
  | zero => omega
  | succ n => rw [stepEdges]; omega

theorem clusters (k n : ℕ) : ready (many k n (emptyPool (k := k))) (k * edges n) := by
  induction n with
  | zero =>
    have h : edges 0 = 0 := rfl
    rw [h,mul_zero]
    exact manyZero k
  | succ n ih =>
    by_cases hz : n = 0
    · subst n
      have h : edges 1 = 0 := rfl
      rw [h,mul_zero]
      exact manyOne k
    suffices ∀ m s : ℕ, m+s=k →
        ready (many m (n+1) (many s n (emptyPool (k := k)))) (k*edges n + m*n) from by
      rw [stepEdges,mul_add]
      exact this k 0 (by omega)
    intro m
    induction m with
    | zero =>
      intro s hs
      have : s = k := by omega
      subst s
      simpa [many] using ih
    | succ m hm =>
      intro s hs e he
      · have hk := Nat.mul_le_mul_left k (least n)
        have hmn : 0 < (m+1)*n := Nat.mul_pos (by omega) (by omega)
        obtain ⟨i,hi⟩ := afford (e := e) (d := n-1) (by
          have := Nat.mul_sub_left_distrib k n 1
          rw [mul_add,mul_one] at hk
          rw [mul_one] at this
          omega)
        have hp := hm s.succ (by omega) (spend e i n) (by
          have := spent (e := e) (i := i) (d := n) (by omega)
          rw [Nat.succ_mul] at he
          omega)
        exact star (by omega) (pullMany (b := n) hp)

/-- A reserve of k², or k times the order of the clique being processed,
suffices for successive single-vertex cuts. -/
theorem stars {P : Pool k} {C n : ℕ} (hp : ready P C) (hc : k*k ≤ C ∨ k*n ≤ C) :
    ready (add n P) (edges n + C) := by
  induction n with
  | zero =>
    intro e he
    exact base (by decide) (hp e (by simpa [edges] using he))
  | succ n ih =>
    have hc' : k*k ≤ C ∨ k*n ≤ C := by
      rw [Nat.mul_succ] at hc
      omega
    intro e he
    rw [stepEdges] at he
    by_cases hz : n = 0
    · subst n
      exact base (by decide) (hp e (by simpa [edges] using he))
    have hn : k*n < ∑ i, e i := by
      rcases hc with h|h
      · have hsq : 2*k*n ≤ k*k + n*n := by
          have h : (2:ℤ)*k*n ≤ (k:ℤ)*k + (n:ℤ)*n := by
            nlinarith [sq_nonneg ((k:ℤ)-n)]
          exact_mod_cast h
        nlinarith [twice n, show 0<n by omega]
      · rw [Nat.mul_succ] at h
        omega
    obtain ⟨i,hi⟩ := afford hn
    apply star (i := i) (by omega)
    apply ih hc'
    have := spent (e := e) (i := i) (d := n) (by omega)
    omega

end Rainbow.Cuts

end

/- From Rainbow/Bundle.lean -/
section
/-! Equal packets covering all cross edges in one row. -/
open Finset
namespace Rainbow
open Cuts
variable {k : ℕ}

def packets (x t : ℕ) : Pool k :=
  fun e => ∃ g : Money k, (∑ i, g i) = x ∧ ∀ i, e i = g i*t

end Rainbow

end

/- From Rainbow/Realize.lean -/
section
/-!
Realise every binary monochromatic cut plan as an edge colouring. A closed
walk which crosses a cut must cross it at least twice. Thus a rainbow
simple cycle could only lie wholly in one of the two recursively coloured
parts. Exact budgets are counted in both orientations.
-/

namespace Rainbow
open Finset

namespace Realization

variable {V : Type*} [DecidableEq V] {k n : ℕ}
    {A B S : Finset V} {c d : V → V → Fin k} {i : Fin k}

noncomputable def glue (A : Finset V) (c d : V → V → Fin k) (i : Fin k) (x y : V) : Fin k :=
  if x ∈ A then (if y ∈ A then c x y else i)
  else (if y ∈ A then i else d x y)

theorem glue_sym (sc : ∀ x y, c x y = c y x) (sd : ∀ x y, d x y = d y x)
    (A : Finset V) (i : Fin k) (x y : V) : glue A c d i x y = glue A c d i y x := by
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;>
    simp [glue, hx, hy, sc x y, sd x y]

private noncomputable def weight (c : V → V → Fin k) (A B : Finset V) (j : Fin k) : ℕ :=
  ∑ x ∈ A, ∑ y ∈ B, if x ≠ y ∧ c x y = j then 1 else 0

private theorem weight_mass (c : V → V → Fin k) (A : Finset V) (j : Fin k) :
    mass c A {j} = weight c A A j := by
  simp only [mass, pairs, card_filter, sum_product, mem_singleton, weight]

private theorem weight_eq (eq : ∀ x ∈ A, ∀ y ∈ B, c x y = d x y) (j : Fin k) :
    weight c A B j = weight d A B j := by
  unfold weight
  apply sum_congr rfl
  intro x hx
  apply sum_congr rfl
  intro y hy
  rw [eq x hx y hy]

private theorem weight_const (dis : Disjoint A B)
    (eq : ∀ x ∈ A, ∀ y ∈ B, c x y = i) (j : Fin k) :
    weight c A B j = if j = i then A.card * B.card else 0 := by
  have h : weight c A B j = ∑ _ ∈ A, ∑ _ ∈ B, if j = i then 1 else 0 := by
    unfold weight
    apply sum_congr rfl
    intro x hx
    apply sum_congr rfl
    intro y hy
    have ne : x ≠ y := fun e => disjoint_left.mp dis hx (e.symm ▸ hy)
    simp only [eq x hx y hy, ne, ne_eq, not_false_eq_true, true_and, eq_comm (a := i)]
  rw [h]
  by_cases ji : j = i <;> simp [ji]

theorem glue_mass (dis : Disjoint A B) (c d : V → V → Fin k) (i j : Fin k) :
    mass (glue A c d i) (A ∪ B) {j} =
      mass c A {j} + mass d B {j} + 2 * (if j = i then A.card * B.card else 0) := by
  let f := glue A c d i
  have apart (y : V) (hy : y ∈ B) : y ∉ A := disjoint_left.mp dis.symm hy
  have split : mass f (A ∪ B) {j} =
      weight f A A j + weight f A B j + (weight f B A j + weight f B B j) := by
    simp only [weight_mass, weight, sum_union dis, sum_add_distrib]
  have aa : weight f A A j = weight c A A j :=
    weight_eq (fun x hx y hy => by simp [f, glue, hx, hy]) j
  have bb : weight f B B j = weight d B B j :=
    weight_eq (fun x hx y hy => by simp [f, glue, apart x hx, apart y hy]) j
  have ab := weight_const (c := f) (i := i) dis
    (fun x hx y hy => by simp [f, glue, hx, apart y hy]) j
  have ba := weight_const (c := f) (i := i) dis.symm
    (fun x hx y hy => by simp [f, glue, apart x hx, hy]) j
  rw [split, aa, bb, ab, ba, mul_comm B.card A.card, weight_mass, weight_mass]
  omega

/-- A closed binary sequence cannot change value at exactly one step. -/
private theorem same_side {l : ℕ} (P : ℕ → Prop) (cl : P l ↔ P 0)
    (once : ∀ a < l, ∀ b < l, ¬(P a ↔ P (a+1)) → ¬(P b ↔ P (b+1)) → a = b) :
    ∀ n ≤ l, P n ↔ P 0 := by
  have stable (a : ℕ) (ha : a < l) : P a ↔ P (a+1) := by
    by_contra change
    have before (m : ℕ) (hm : m ≤ a) : P m ↔ P 0 := by
      induction m with
      | zero => rfl
      | succ m ih =>
        have step : P m ↔ P (m+1) := by
          by_contra bad
          have := once a ha m (by omega) change bad
          omega
        exact step.symm.trans (ih (by omega))
    have after (m : ℕ) (lo : a+1 ≤ m) (hi : m ≤ l) : P (a+1) ↔ P m := by
      induction m, lo using Nat.le_induction with
      | base => rfl
      | succ m lo ih =>
        apply (ih (by omega)).trans
        by_contra bad
        have := once a ha m (by omega) change bad
        omega
    exact change ((before a le_rfl).trans (cl.symm.trans (after l ha le_rfl).symm))
  intro n hn
  induction n with
  | zero => rfl
  | succ n ih => exact (stable n hn).symm.trans (ih (by omega))

theorem glue_cycle (c d : V → V → Fin k) (i : Fin k) {l : ℕ}
    (cycle : RingIn (glue A c d i) (A ∪ B) ∅ l) :
    RingIn c A ∅ l ∨ RingIn d B ∅ l := by
  obtain ⟨a, cl, vi, ei, mem⟩ := cycle
  have cross (n : ℕ) (chg : ¬(a n ∈ A ↔ a (n+1) ∈ A)) :
      glue A c d i (a n) (a (n+1)) = i := by
    by_cases h : a n ∈ A <;> by_cases g : a (n+1) ∈ A <;> simp_all only
      [glue, h, g, if_true, if_false, iff_self, not_true_eq_false]
  have side : ∀ n ≤ l, a n ∈ A ↔ a 0 ∈ A := by
    refine same_side (fun t => a t ∈ A) (by simp only [cl]) ?_
    intro m hm n hn cm cn
    exact ei (mem_range.mpr hm) (mem_range.mpr hn) ((cross m cm).trans (cross n cn).symm)
  by_cases loc : a 0 ∈ A
  · left
    have inside (j : ℕ) (hj : j ≤ l) := (side j hj).mpr loc
    refine ⟨a, cl, vi, ei.congr ?_, fun j hj => ⟨inside j hj.le, by simp⟩⟩
    intro j hj
    have lt := mem_range.mp hj
    simp only [glue, inside j lt.le, inside (j+1) lt, if_true]
  · right
    have outside (j : ℕ) (hj : j ≤ l) : a j ∉ A := mt (side j hj).mp loc
    refine ⟨a, cl, vi, ei.congr ?_, fun j hj => ⟨?_, by simp⟩⟩
    · intro j hj
      have lt := mem_range.mp hj
      simp only [glue, outside j lt.le, outside (j+1) lt, if_false]
    · exact (mem_union.mp (mem j hj).1).resolve_left (outside j hj.le)

theorem on_set (hk : 1 ≤ k) {w : Fin k → ℕ} (p : Plan n w) (S : Finset V)
    (hs : S.card = n) :
    ∃ c : V → V → Fin k, (∀ x y, c x y = c y x) ∧
      (∀ i, mass c S {i} = 2*w i) ∧ ∀ l, 3 ≤ l → ¬ RingIn c S ∅ l := by
  induction p generalizing S with
  | @single n small =>
    have eq := card_le_one.mp (hs.le.trans small)
    let c : V → V → Fin k := fun _ _ => ⟨0, hk⟩
    refine ⟨c, fun _ _ => rfl, fun i => ?_, ?_⟩
    · have emp : pairs c S {i} = ∅ := by
        apply eq_empty_iff_forall_not_mem.mpr
        rintro ⟨x,y⟩ h
        obtain ⟨hx,hy,ne,_⟩ := mem_pairs.mp h
        exact ne (eq x hx y hy)
      simp [mass, emp]
    · rintro l hl ⟨a, _, vi, _, mem⟩
      have bad : 0 = (1:ℕ) := vi (mem_range.mpr (by omega)) (mem_range.mpr (by omega))
        (eq _ (mem 0 (by omega)).1 _ (mem 1 (by omega)).1)
      omega
  | @join a b f g i _ _ left right =>
    obtain ⟨A, sub, ha⟩ := le_card_iff_exists_subset_card.mp (show a ≤ S.card by omega)
    let B := S \ A
    have hU : A ∪ B = S := union_sdiff_of_subset sub
    have hd : Disjoint A B := disjoint_sdiff
    have hb : B.card = b := by
      have := card_union_of_disjoint hd
      rw [hU] at this
      omega
    obtain ⟨c, sc, wc, nc⟩ := left A ha
    obtain ⟨d, sd, wd, nd⟩ := right B hb
    refine ⟨glue A c d i, glue_sym sc sd A i, ?_, ?_⟩
    · intro j
      have m := glue_mass hd c d i j
      rw [hU, wc, wd, ha, hb] at m
      dsimp only
      omega
    · intro l hl cyc
      rw [← hU] at cyc
      exact (glue_cycle c d i cyc).elim (nc l hl) (nd l hl)

end Realization

/-- Exact prescribed edge counts on the complete graph. The same colouring
avoids all rainbow cycles, of every length at least three. -/
theorem realize {k n : ℕ} (hk : 1 ≤ k) {w : Fin k → ℕ} (p : Plan n w) :
    ∃ c : Fin n → Fin n → Fin k, (∀ x y, c x y = c y x) ∧
      (∀ i, mass c univ {i} = 2*w i) ∧ ∀ l, 3 ≤ l → ¬ RingIn c univ ∅ l :=
  Realization.on_set hk p univ (by simp)

end Rainbow

end

/- From Rainbow/Reserve.lean -/
section
/-! Keep the entire packet account separate from the reserve of cut cliques.
Only k times the width (not k squared) is needed in the latter account.
Adapted from the cut-plan lemmas in UpperGrowth and UpperPotential. -/
open Real Finset
namespace Rainbow.Cuts

def withPackets {k : ℕ} (P : Pool k) (N u : ℕ) : Pool k :=
  fun e => ∃ f g, P f ∧ packets N u g ∧ ∀ i, e i = f i + g i

theorem packets_commute {k : ℕ} {P : Pool k} {N u t : ℕ} :
    withPackets (add t P) N u = add t (withPackets P N u) := by
  funext e
  apply propext
  constructor
  · rintro ⟨f,g,⟨a,b,x,y,h⟩,z,j⟩
    exact ⟨a,_,x,⟨b,g,y,z,fun _ => rfl⟩,fun i => by rw [j,h,add_assoc]⟩
  · rintro ⟨a,b,x,⟨f,g,y,z,h⟩,j⟩
    exact ⟨_,g,⟨a,f,x,y,fun _ => rfl⟩,z,fun i => by rw [j,h,add_assoc]⟩

theorem with_ready {k C u N : ℕ} {P : Pool k} (hp : ready P C) (hu : 0 < u)
    (large : k*u ≤ C) : ready (withPackets P N u) (C+N*u) := by
  intro e he
  have take (m : ℕ) (e : Money k) (he : (∑ i, e i) = C+m*u) :
      withPackets P m u e := by
    induction m generalizing e with
    | zero =>
      refine ⟨e,0,hp _ (by simpa using he),⟨0,by simp,by simp⟩,by simp⟩
    | succ m ih =>
      rw [Nat.succ_mul] at he
      obtain ⟨i,hi⟩ := afford (e := e) (d := u) (by omega)
      have fit : u ≤ e i := by omega
      obtain ⟨f,g,p,⟨w,ws,hg⟩,eq⟩ := ih (spend e i u) (by have := spent fit; omega)
      refine ⟨f,_,p,⟨fun j => w j + if j = i then 1 else 0,?_,fun _ => rfl⟩,?_⟩
      · simp [sum_add_distrib,Finset.sum_ite_eq',ws]
      intro j
      have re := refund fit j
      rw [eq,hg] at re
      change e j = f j + (w j + (if j = i then 1 else 0))*u
      rw [add_mul,← add_assoc]
      by_cases hji : j = i <;> simpa [hji] using re.symm
  exact take N e he

end Rainbow.Cuts

end

/- From Rainbow/Payments.lean -/
section
open Finset
namespace Rainbow.Nested
open Cuts
variable {k x u v t m N C r : ℕ}

noncomputable def bill (u x : ℕ) := edges x + x*u
lemma bill_next (u x : ℕ) : bill u (x+1) = bill u x + (u+x) := by
  unfold bill
  rw [stepEdges,Nat.succ_mul]
  omega
end Rainbow.Nested

end

/- From Rainbow/Sums.lean -/
section
open Finset
namespace Rainbow.Long
open Cuts Nested
variable {k x u v s t m N C r : ℕ}

inductive Base {k : ℕ} (v s : ℕ) : ℕ → Money k → Prop
  | ground {f} (p : Plan (v-s) f) : Base v s v f
  | grow {u f} (p : Base v s u f) (i : Fin k) :
    Base v s (u+1) (fun l => f l + if l=i then u else 0)

noncomputable def seed (u v s : ℕ) := edges (v-s) + bill v (u-v)

lemma units (N : ℕ) : ready (packets (k:=k) N 1) (N*1) := by
  intro e he
  exact ⟨e,by simpa using he,by simp⟩
end Rainbow.Long

end

/- From Rainbow/Seven.lean -/
section
open Finset
namespace Rainbow.Long
open Cuts Nested
variable {k x u v s t m N C r : ℕ}
lemma safe6 {y : ℕ} (hk : 1 ≤ k) (h : k*k ≤ x*u) :
    k*(u+y-u)+(y+1)*u < seed u v s + bill u (y+1) + C + (0+x)*u := by
  rw [Nat.add_sub_cancel_left,zero_add]
  unfold bill
  have aux : 2*k*y ≤ k*k + y*y := by
    have s : 2*(k:ℤ)*y ≤ (k:ℤ)*k + (y:ℤ)*y := by nlinarith [sq_nonneg ((k:ℤ)-y)]
    exact_mod_cast s
  linarith only [aux,twice (y+1),h,Nat.zero_le (seed u v s),Nat.zero_le C,
    Nat.mul_pos hk hk,Nat.zero_le y]
lemma outside6 {y z : ℕ} (lt : t ≤ u) (big : 4*k ≤ y) (py : 0 < y) :
    k*(u+y-t)+(y+1)*t < seed u v s + bill u (y+1) + C + z*t := by
  rw [bill_next]
  unfold bill
  linarith only [Nat.mul_le_mul_left k (Nat.sub_le (u+y) t),twice y,
    Nat.zero_le C,Nat.zero_le (seed u v s),Nat.zero_le u,
    Nat.mul_le_mul_right (u-t) (show k ≤ y by omega),Nat.mul_le_mul_right y big,py, Nat.zero_le (z*t), Nat.mul_le_mul_left y lt, Nat.zero_le (k*t),Nat.zero_le (y*t),Nat.zero_le t,lt, congrArg (k*·) (show u+y-t = u-t+y by omega),congrArg (y*·) (Nat.sub_add_cancel lt),congrArg (k*·) (Nat.sub_add_cancel lt)]

end Rainbow.Long

end
end

/- Targets.lean -/
section
open Finset
namespace Rainbow.Cascade
open ChainRate

def AtMost (m d : ℕ) : Prop := by
  classical
  exact ∀ T ⊆ range (2*m+1), T.Nonempty → ∃ x ∈ T, (T.filter (loose m x)).card ≤ d

theorem targets {m : ℕ} (hm : 0 < m) :
    (range (2*m+1)).card = 2*m+1 ∧
    (∀ i ∈ range 3, ∀ j ∈ range 3, i ≠ j → loose m i j) ∧
    AtMost m 2 ∧ ¬ AtMost m 1 := by
  classical
  have tri (i) (hi : i ∈ range 3) (j) (hj : j ∈ range 3) (ne : i ≠ j) : loose m i j := by
    have := mem_range.mp hi
    have := mem_range.mp hj
    exact ⟨ne,0,hm,by omega,by omega,by omega,by omega⟩
  refine ⟨card_range _,tri,?_,?_⟩
  · intro T _ nt
    let x := T.max' nt
    refine ⟨x,max'_mem ..,?_⟩
    have sub : T.filter (loose m x) ⊆ {x-1,x-2} := by
      intro y hy
      obtain ⟨yt,ne,i,_,a,b,u,v⟩ := mem_filter.mp hy
      have le : y ≤ x := le_max' T y yt
      rw [mem_insert,mem_singleton]
      omega
    exact (card_le_card sub).trans ((card_insert_le ..).trans (by simp))
  intro h
  obtain ⟨x,hx,l⟩ := h (range 3) (range_mono (by omega)) (by simp)
  have sub : (range 3).erase x ⊆ (range 3).filter (loose m x) := by
    intro y hy
    have r := mem_erase.mp hy
    exact mem_filter.mpr ⟨r.2,tri x hx y r.2 r.1.symm⟩
  have z := (card_le_card sub).trans l
  rw [card_erase_of_mem hx,card_range] at z
  omega

end Rainbow.Cascade
end

/- Start.lean -/
section
open Finset
namespace Rainbow.Cuts
lemma auxiliary {k r : ℕ}
    (hr : 1 ≤ r) (hk : 1 ≤ k) (hl : k ≤ edges r)
    (m p : ℕ) (hmp : m+p=k) :
    ready (add ((7*k+m)*r) (many p r (emptyPool (k := k))))
      (edges ((7*k+m)*r) + p*edges r) := by
  have hkr : 1 ≤ k*r := Nat.mul_pos hk hr
  induction m generalizing p with
  | zero =>
    have : p=k := by omega
    subst p
    exact stars (clusters k r) (.inl (Nat.mul_le_mul_left k hl))
  | succ m ih =>
    intro e he
    rw [← add_assoc,Nat.succ_mul] at he ⊢
    let y := (7*k+m)*r
    have hy : 7*(k*r) ≤ y := by unfold y; nlinarith
    have hy' : 0 < y := by omega
    have hpay : k*(y*r) < ∑ i, e i := by
      change (∑ i, e i) = edges (y+r) + p*edges r at he
      nlinarith only [twice (y+r),he,Nat.zero_le (p*edges r),
        Nat.mul_le_mul_left y hy, Nat.mul_le_mul_left y (show 1 ≤ r by omega),
        Nat.mul_le_mul_left r (show 1 ≤ r by omega),hy',Nat.zero_le (k*r*y)]
    obtain ⟨i, hi⟩ := afford hpay
    apply splitCut (Nat.le_of_succ_le hi)
    apply ih (p+1) (by omega)
    have := spent (Nat.le_of_succ_le hi)
    rw [cross] at he
    rw [Nat.succ_mul p (edges r)]
    unfold y at this ⊢
    omega

lemma fullPlan {k : ℕ} (hk : 1 ≤ k) :
    ready (Plan (k:=k) (8*k*(2*k))) (edges (8*k*(2*k))) := by
  intro e he
  have cap : k ≤ edges (2*k) := by nlinarith [twice (2*k)]
  have h := auxiliary (by omega : 1 ≤ 2*k) hk cap k 0 (by omega)
  rw [show 7*k+k = 8*k by omega,zero_mul,add_zero] at h
  obtain ⟨f,g,hf,hg,hh⟩ := h e he
  change g = 0 at hg
  have : e = f := by funext j; simpa [hg] using hh j
  rwa [this]

lemma extendPlan {k m n : ℕ} (hm : 2*k < m) (hn : m ≤ n)
    (hp : ready (Plan (k := k) m) (edges m)) :
    ready (Plan (k := k) n) (edges n) := by
  induction n, hn using Nat.le_induction with
  | base => exact hp
  | succ x hmx ih =>
    intro e he
    rw [stepEdges] at he
    have hpay : k*x < ∑ i, e i := by
      nlinarith [twice x]
    obtain ⟨i,hi⟩ := afford hpay
    have h : x ≤ e i := by omega
    have p := ih (spend e i x) (by have := spent h; omega)
    have h' := Plan.join i p (Plan.single (k := k) (show 1 ≤ 1 by decide))
    simpa only [Pi.zero_apply,add_zero,mul_one,refund h] using h'

end Rainbow.Cuts

namespace Rainbow
open ChainRate
variable {m k n : ℕ}

noncomputable def threshold (m k : ℕ) : ℕ :=
  sInf {a | Graph.Universal (range (2*m+1)) (loose m) k a}

lemma triangleOfCopy {c : Fin n → Fin n → Fin k}
    (hm : 1 ≤ m) (p : Graph.Copy c (range (2*m+1)) (loose m)) :
    RingIn c univ ∅ 3 := by
  obtain ⟨f,sub,rain⟩ := p
  let g := fun i : ℕ => if i < 3 then i else 0
  have idg (i) (hi : i < 3) : g i = i := if_pos hi
  have step (i) : g (i+1) < 3 := by unfold g;split <;> omega
  have edge (i) (hi : i < 3) : loose m i (g (i+1)) := by
    have := step i
    exact ⟨by unfold g;split <;> omega,0,hm,by omega,by omega,by omega,by omega⟩
  refine ⟨fun i => f (g i),rfl,?_,?_,fun i _ => by simp⟩
  · intro i hi j hj eq
    have a := mem_range.mp hi
    have b := mem_range.mp hj
    simp only [idg _ a,idg _ b] at eq
    exact sub (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) eq
  intro i hi j hj eq
  have a := mem_range.mp hi
  have b := mem_range.mp hj
  simp only [idg _ a,idg _ b] at eq
  have := step i
  have := step j
  rcases rain _ (mem_range.mpr (by omega)) _ (mem_range.mpr (by omega)) (edge i a)
    _ (mem_range.mpr (by omega)) _ (mem_range.mpr (by omega)) (edge j b) eq with h|h
  · exact h.1
  unfold g at h;split_ifs at h <;> omega

theorem leastThreshold (hm : 1 ≤ m) (hk : 1 ≤ k) :
    IsLeast {a | Graph.Universal (range (2*m+1)) (loose m) k a} (threshold m k) := by
  refine ⟨Nat.sInf_mem ?_,fun _ a => Nat.sInf_le a⟩
  refine ⟨8*k*(2*k),?_⟩
  intro n hn e he
  have h := Cuts.extendPlan (by nlinarith : 2*k < 8*k*(2*k)) hn (Cuts.fullPlan hk)
  obtain ⟨c,s,mass,free⟩ := realize hk (h e he)
  exact ⟨c,s,mass,fun p => free 3 le_rfl (triangleOfCopy hm p)⟩

end Rainbow
end



/- ShortBasic.lean -/
section
open Finset
namespace ShortChain

variable {V C : Type*} [DecidableEq V] [DecidableEq C]

noncomputable def pairs (c : V → V → C) (S : Finset V) (B : Finset C) :=
  (S ×ˢ S).filter fun p => p.1 ≠ p.2 ∧ c p.1 p.2 ∈ B

noncomputable def mass (c : V → V → C) (S : Finset V) (B : Finset C) :=
  (pairs c S B).card

noncomputable def nbr (c : V → V → C) (S : Finset V) (B : Finset C) (x : V) :=
  S.filter fun y => x ≠ y ∧ c x y ∈ B

noncomputable def palette (c : V → V → C) (S : Finset V) (x : V) :=
  (S.erase x).image (c x)

structure Caps (c : V → V → C) (S : Finset V) (B : Finset C) (b A : ℕ) : Prop where
  sym : ∀ x y, c x y = c y x
  pos : 1 ≤ b
  sq : A ≤ b^2
  all : ∀ i, mass c S {i} ≤ 2*A
  small : ∀ i ∈ B, mass c S {i} ≤ 2*b

def RingIn (c : V → V → C) (S : Finset V) (F : Finset C) (l : ℕ) : Prop :=
  ∃ f : ℕ → V, f l = f 0 ∧ Set.InjOn f ↑(range l) ∧
    Set.InjOn (fun i => c (f i) (f (i+1))) ↑(range l) ∧
    ∀ i < l, f i ∈ S ∧ c (f i) (f (i+1)) ∉ F

noncomputable def core (c : V → V → C) (S : Finset V) (F : Finset C) (q : ℕ) :=
  S.filter fun x => q < (palette c S x \ F).card

noncomputable def cutOff (h : ℕ) := 100*h^4

noncomputable def bound (h b A n : ℕ) : ℝ :=
  ((cutOff h : ℝ) * b)^2 + 16 * (h:ℝ)^3 * A * (1 + Real.log n)

end ShortChain

end


/- ShortTrail.lean -/
section
set_option linter.unusedSectionVars false
open Finset
namespace ShortChain
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T X Y : Finset V} {B F : Finset C} {b A h : ℕ} {c : V → V → C}

noncomputable def verts (f : ℕ → V) (m : ℕ) := (range (m+1)).image f

noncomputable def links (c : V → V → C) (f : ℕ → V) (m : ℕ) :=
  (range m).image fun i => c (f i) (f (i+1))

structure Trail (c : V → V → C) (S : Finset V) (F : Finset C)
    (f : ℕ → V) (m : ℕ) : Prop where
  inj : Set.InjOn f ↑(range (m+1))
  diff : Set.InjOn (fun i => c (f i) (f (i+1))) ↑(range m)
  sub : ∀ i ≤ m, f i ∈ S
  ok : ∀ i < m, c (f i) (f (i+1)) ∉ F

variable {f : ℕ → V} {m : ℕ} {x : V}

lemma mem_vert (f : ℕ → V) {i m : ℕ} (h : i ≤ m) : f i ∈ verts f m :=
  mem_image.mpr ⟨i,mem_range.mpr (by omega),rfl⟩

lemma mem_link (c : V → V → C) (f : ℕ → V) {i m : ℕ} (h : i < m) :
    c (f i) (f (i+1)) ∈ links c f m := mem_image.mpr ⟨i,mem_range.mpr h,rfl⟩

lemma verts_le (f : ℕ → V) (m : ℕ) : (verts f m).card ≤ m+1 :=
  card_image_le.trans_eq (card_range _)

lemma links_le (c : V → V → C) (f : ℕ → V) (m : ℕ) : (links c f m).card ≤ m :=
  card_image_le.trans_eq (card_range _)

lemma Trail.start (c : V → V → C) (F : Finset C) (hx : x ∈ S) :
    Trail c S F (fun _ => x) 0 where
  inj := by simp
  diff := by simp
  sub := by intros; exact hx
  ok := by simp

noncomputable def snoc (f : ℕ → V) (m : ℕ) (x : V) (i : ℕ) := if i ≤ m then f i else x

@[simp] lemma snoc_old (f : ℕ → V) (x : V) {i m : ℕ} (hi : i ≤ m) :
    snoc f m x i = f i := if_pos hi
@[simp] lemma snoc_last (f : ℕ → V) (m : ℕ) (x : V) :
    snoc f m x (m+1) = x := if_neg (by omega)

lemma add_inj {W : Type*} {a g : ℕ → W} {n : ℕ}
    (i : Set.InjOn a ↑(range n)) (e : ∀ j < n, g j = a j)
    (d : ∀ j < n, a j ≠ g n) : Set.InjOn g ↑(range (n+1)) := by
  intro j hj k hk he
  simp only [mem_coe,mem_range] at hj hk
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj|rfl <;>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hk|rfl
  · rw [e _ hj, e _ hk] at he
    exact i (mem_range.mpr hj) (mem_range.mpr hk) he
  · exact (d _ hj ((e _ hj).symm.trans he)).elim
  · exact (d _ hk ((e _ hk).symm.trans he.symm)).elim
  · rfl

lemma Trail.diff_snoc (P : Trail c S F f m) (d : c (f m) x ∉ links c f m) :
    Set.InjOn (fun i => c (snoc f m x i) (snoc f m x (i+1))) ↑(range (m+1)) := by
  apply add_inj P.diff
  · intro j hj
    simp only [snoc_old f x (Nat.le_of_lt hj),snoc_old f x (Nat.succ_le_of_lt hj)]
  · intro j hj
    simp only [snoc_last,snoc_old f x (le_refl m)]
    exact fun he => d (he ▸ mem_link c f hj)

lemma Trail.step (P : Trail c S F f m) (hx : x ∈ S) (hv : x ∉ verts f m)
    (hc : c (f m) x ∉ F) (d : c (f m) x ∉ links c f m) :
    Trail c S F (snoc f m x) (m+1) where
  inj := by
    apply add_inj P.inj
    · intro j hj; exact snoc_old _ _ (by omega)
    · intro j hj; rw [snoc_last]; exact fun e => hv (e ▸ mem_vert f (show j ≤ m by omega))
  diff := P.diff_snoc d
  sub := by
    intro j hj
    rcases Nat.lt_or_eq_of_le hj with hj|rfl
    · rw [snoc_old _ _ (Nat.le_of_lt_succ hj)]; exact P.sub _ (by omega)
    · rwa [snoc_last]
  ok := by
    intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj|rfl
    · rw [snoc_old _ _ (Nat.le_of_lt hj),snoc_old _ _ (Nat.succ_le_of_lt hj)]; exact P.ok j hj
    · rwa [snoc_last,snoc_old _ _ (le_refl _)]

lemma Trail.close (P : Trail c S F f m) (hc : c (f m) (f 0) ∉ F)
    (d : c (f m) (f 0) ∉ links c f m) : RingIn c S F (m+1) := by
  refine ⟨snoc f m (f 0), by rw [snoc_last,snoc_old _ _ (Nat.zero_le m)], ?_, P.diff_snoc d, ?_⟩
  · intro i hi j hj e
    simp only [mem_coe,mem_range] at hi hj
    rw [snoc_old _ _ (Nat.le_of_lt_succ hi),snoc_old _ _ (Nat.le_of_lt_succ hj)] at e
    exact P.inj (mem_range.mpr hi) (mem_range.mpr hj) e
  · intro i hi
    rw [snoc_old _ _ (Nat.le_of_lt_succ hi)]
    refine ⟨P.sub _ (by omega),?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|rfl
    · rw [snoc_old _ _ (Nat.succ_le_of_lt hi)]; exact P.ok i hi
    · rwa [snoc_last]

lemma verts_snoc (f : ℕ → V) (m : ℕ) (x : V) :
    verts (snoc f m x) (m+1) = insert x (verts f m) := by
  unfold verts
  rw [range_add_one, image_insert,snoc_last]
  congr 1
  exact image_congr (fun i hi => snoc_old _ _ (Nat.le_of_lt_succ (mem_range.mp hi)))

lemma links_snoc (c : V → V → C) (f : ℕ → V) (m : ℕ) (x : V) :
    links c (snoc f m x) (m+1) = insert (c (f m) x) (links c f m) := by
  unfold links
  rw [range_add_one, image_insert,snoc_last,snoc_old _ _ (le_refl m)]
  congr 1
  apply image_congr
  intro i hi
  simp only [snoc_old f x (Nat.le_of_lt (mem_range.mp hi)),snoc_old f x (Nat.succ_le_of_lt (mem_range.mp hi))]

lemma Trail.clean (P : Trail c S F f m) : Disjoint (links c f m) F := by
  rw [disjoint_left]
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  exact P.ok j (mem_range.mp hj)

lemma RingIn.mono {l : ℕ} (P : RingIn c T F l) (ht : T ⊆ S) : RingIn c S F l := by
  obtain ⟨g,a,e,d,p⟩ := P
  exact ⟨g,a,e,d,fun i hi => ⟨ht (p i hi).1,(p i hi).2⟩⟩

end ShortChain

end


/- ShortCounts.lean -/
section
/-! Counts of oriented edges. Symmetry is used explicitly where both
orientations must contribute equally. -/

open Finset
namespace ShortChain

variable {V C : Type*} [DecidableEq V] [DecidableEq C]
variable {c : V → V → C} {S T X Y : Finset V} {B F : Finset C} {x y : V} {b A : ℕ}

@[simp] lemma mem_pairs :
    (x,y) ∈ pairs c S B ↔ x ∈ S ∧ y ∈ S ∧ x ≠ y ∧ c x y ∈ B := by
  simp [pairs, and_assoc]

@[simp] lemma mem_nbr :
    y ∈ nbr c S B x ↔ y ∈ S ∧ x ≠ y ∧ c x y ∈ B := by
  simp [nbr]

lemma mass_mono (hT : T ⊆ S) (hF : F ⊆ B) : mass c T F ≤ mass c S B := by
  apply card_le_card
  rintro ⟨x,y⟩ h
  obtain ⟨hx, hy, hn, hc⟩ := mem_pairs.mp h
  exact mem_pairs.mpr ⟨hT hx, hT hy, hn, hF hc⟩

lemma Caps.sub (H : Caps c S B b A) (hT : T ⊆ S) (hF : F ⊆ B) : Caps c T F b A :=
  ⟨H.sym, H.pos, H.sq, fun i => (mass_mono hT Subset.rfl).trans (H.all i),
    fun i hi => (mass_mono hT Subset.rfl).trans (H.small i (hF hi))⟩

lemma mass_sum (c : V → V → C) (S : Finset V) (B : Finset C) :
    mass c S B = ∑ i ∈ B, mass c S {i} := by
  symm
  simpa only [mass, pairs, mem_singleton, filter_filter] using
    sum_card_fiberwise_eq_card_filter
      ((S ×ˢ S).filter fun p => p.1 ≠ p.2) B (fun p => c p.1 p.2)

lemma mass_le (c : V → V → C) (S : Finset V) (B : Finset C) : mass c S B ≤ S.card^2 := by
  unfold mass pairs
  exact (card_filter_le _ _).trans (by rw [card_product, sq])

lemma mass_bound (c : V → V → C) (S : Finset V) (B : Finset C) (d : ℕ)
    (H : ∀ i ∈ B, mass c S {i} ≤ 2*d) : mass c S B ≤ B.card * (2*d) := by
  rw [mass_sum]
  exact (sum_le_sum H).trans (by simp)

private noncomputable def box (c : V → V → C) (X Y : Finset V) (B : Finset C) :=
  (X ×ˢ Y).filter fun p => p.1 ≠ p.2 ∧ c p.1 p.2 ∈ B

private lemma mem_box :
    (x,y) ∈ box c X Y B ↔ x ∈ X ∧ y ∈ Y ∧ x ≠ y ∧ c x y ∈ B := by
  simp [box, and_assoc]

private lemma box_rows (c : V → V → C) (X Y : Finset V) (B : Finset C) :
    (box c X Y B).card = ∑ x ∈ X, (nbr c Y B x).card := by
  simp only [box, nbr, card_eq_sum_ones, sum_filter, sum_product]

private lemma box_swap (hs : ∀ x y, c x y = c y x) (X Y : Finset V) (B : Finset C) :
    (box c X Y B).card = (box c Y X B).card := by
  apply card_bijective Prod.swap (Equiv.prodComm V V).bijective
  rintro ⟨x,y⟩
  simp only [Prod.swap_prod_mk, mem_box]
  rw [hs x y, ne_comm]
  exact and_left_comm

lemma mass_rows (c : V → V → C) (S : Finset V) (B : Finset C) :
    mass c S B = ∑ x ∈ S, (nbr c S B x).card := box_rows c S S B

lemma across (hs : ∀ x y, c x y = c y x) (hX : X ⊆ S) (hY : Y ⊆ S)
    (hd : Disjoint X Y) (B : Finset C) :
    2 * (∑ x ∈ X, (nbr c Y B x).card) ≤ mass c S B := by
  have h : Disjoint (box c X Y B) (box c Y X B) := by
    apply disjoint_left.mpr
    rintro ⟨x,y⟩ h₁ h₂
    exact disjoint_left.mp hd (mem_box.mp h₁).1 (mem_box.mp h₂).1
  rw [← box_rows, two_mul]
  calc
    _ = (box c X Y B ∪ box c Y X B).card := by
      rw [card_union_of_disjoint h, box_swap hs X Y B]
    _ ≤ mass c S B := by
      apply card_le_card
      rintro ⟨x,y⟩ hxy
      rcases mem_union.mp hxy with ha | ha
      · obtain ⟨hx,hy,hn,hc⟩ := mem_box.mp ha
        exact mem_pairs.mpr ⟨hX hx,hY hy,hn,hc⟩
      · obtain ⟨hx,hy,hn,hc⟩ := mem_box.mp ha
        exact mem_pairs.mpr ⟨hY hx,hX hy,hn,hc⟩

lemma degree_bound (hs : ∀ x y, c x y = c y x) {x : V} (hx : x ∈ S) {i : C}
    (hi : mass c S {i} ≤ 2*b) : (nbr c S {i} x).card ≤ b := by
  have h := (across hs (singleton_subset_iff.mpr hx) (erase_subset x S)
    (by simp) {i}).trans hi
  have he : nbr c (S.erase x) {i} x = nbr c S {i} x := by
    ext y
    simp only [mem_nbr, mem_erase]
    exact ⟨fun t => ⟨t.1.2,t.2⟩, fun t => ⟨⟨t.2.1.symm,t.1⟩,t.2⟩⟩
  rw [sum_singleton, he] at h
  omega


lemma mass_drop (hs : ∀ x y, c x y = c y x) (B : Finset C) (hT : T ⊆ S) :
    mass c S B ≤ mass c T B + 2 * ∑ x ∈ S \ T, (nbr c S B x).card := by
  have h : pairs c S B ⊆ pairs c T B ∪ (box c (S \ T) S B ∪ box c S (S \ T) B) := by
    rintro ⟨x,y⟩ hxy
    obtain ⟨hx,hy,hn,hc⟩ := mem_pairs.mp hxy
    by_cases hxt : x ∈ T
    · by_cases hyt : y ∈ T
      · exact mem_union_left _ (mem_pairs.mpr ⟨hxt,hyt,hn,hc⟩)
      · exact mem_union_right _ (mem_union_right _
          (mem_box.mpr ⟨hT hxt, mem_sdiff.mpr ⟨hy,hyt⟩,hn,hc⟩))
    · exact mem_union_right _ (mem_union_left _
        (mem_box.mpr ⟨mem_sdiff.mpr ⟨hx,hxt⟩,hy,hn,hc⟩))
  refine (card_le_card h).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  apply (card_union_le _ _).trans
  rw [box_swap hs S (S \ T) B, box_rows, two_mul]

lemma remove_loss (H : Caps c S B b A) (T : Finset V) (ht : T ⊆ S)
    (D : Finset V) (F : Finset C) :
    mass c T B ≤ mass c (T \ D) (B \ F) + 2*D.card*S.card + 2*F.card*b := by
  have hdeg : (∑ x ∈ T \ (T \ D), (nbr c T B x).card) ≤ D.card*S.card := by
    have hsub : T \ (T \ D) ⊆ D := by
      intro x hx
      obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hx
      by_contra h
      exact h₂ (mem_sdiff.mpr ⟨h₁,h⟩)
    calc
      _ ≤ ∑ _x ∈ T \ (T \ D), S.card := by
        exact sum_le_sum fun _ _ => (card_filter_le _ _).trans (card_le_card ht)
      _ = (T \ (T \ D)).card * S.card := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (card_le_card hsub)
  have hcol : mass c (T \ D) B ≤ mass c (T \ D) (B \ F) + 2*F.card*b := by
    have hsub : pairs c (T \ D) B ⊆ pairs c (T \ D) (B \ F) ∪ pairs c (T \ D) (B ∩ F) := by
      rintro ⟨x,y⟩ hxy
      obtain ⟨hx,hy,hn,hc⟩ := mem_pairs.mp hxy
      by_cases hf : c x y ∈ F
      · exact mem_union_right _ (mem_pairs.mpr ⟨hx,hy,hn,mem_inter.mpr ⟨hc,hf⟩⟩)
      · exact mem_union_left _ (mem_pairs.mpr ⟨hx,hy,hn,mem_sdiff.mpr ⟨hc,hf⟩⟩)
    refine (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
    have h' := H.sub (sdiff_subset (t := D) |>.trans ht) (show B ∩ F ⊆ B from inter_subset_left)
    apply (mass_bound c (T \ D) (B ∩ F) b h'.small).trans
    rw [← mul_assoc, mul_comm _ 2]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (card_le_card inter_subset_right))
  have hd := mass_drop H.sym B (show T \ D ⊆ T from sdiff_subset)
  rw [mul_assoc 2 D.card]
  omega

end ShortChain

end


/- ShortStar.lean -/
section
/-! In the absence of a long enough monochromatic star, close a rainbow
path in three more edges. A double count handles the collision between
the last two colours. -/

set_option linter.unusedSectionVars false
open Finset
namespace ShortChain
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T X Y : Finset V} {B F : Finset C} {b A h : ℕ} {c : V → V → C}

variable {s t m : ℕ} {f : ℕ → V}

structure Sparse (c : V → V → C) (S : Finset V) (F : Finset C) (s t : ℕ) : Prop where
  sym : ∀ x y, c x y = c y x
  lim : ∀ x ∈ S, ∀ i ∉ F, (nbr c S {i} x).card ≤ s
  ban : ∀ x ∈ S, (nbr c S F x).card ≤ t

lemma Sparse.used (D : Sparse c S F s t) (P : Trail c S F f m) {x : V} (hx : x ∈ S) :
    (nbr c S (F ∪ links c f m) x).card ≤ t + m*s := by
  let g := fun i => nbr c S {i} x
  have h : nbr c S (F ∪ links c f m) x ⊆
      nbr c S F x ∪ (links c f m).biUnion g := by
    intro y hy
    obtain ⟨a,e,d⟩ := mem_nbr.mp hy
    rcases mem_union.mp d with u|u
    · exact mem_union_left _ (mem_nbr.mpr ⟨a,e,u⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨_,u,mem_nbr.mpr ⟨a,e,mem_singleton_self _⟩⟩)
  exact (card_le_card h).trans ((card_union_le _ _).trans (Nat.add_le_add (D.ban x hx)
    ((card_biUnion_le_card_mul _ g _ (fun i hi => D.lim x hx i
      (disjoint_left.mp P.clean hi))).trans (Nat.mul_le_mul_right _ (links_le _ _ _)))))

noncomputable def choices (c : V → V → C) (S : Finset V) (F : Finset C) (f : ℕ → V) (m : ℕ) :=
  S \ (verts f m ∪ nbr c S (F ∪ links c f m) (f m))

lemma Sparse.room (D : Sparse c S F s t) (P : Trail c S F f m) :
    S.card ≤ (choices c S F f m).card + (m+1 + (t+m*s)) := by
  unfold choices
  exact card_le_card_sdiff_add_card.trans (Nat.add_le_add_left
    ((card_union_le _ _).trans (Nat.add_le_add (verts_le f m) (D.used P (P.sub m le_rfl)))) _)

lemma fresh {i : ℕ} (hi : i ≤ m) {y : V} (hy : y ∈ S) (hv : y ∉ verts f m)
    (hu : y ∉ nbr c S (F ∪ links c f m) (f i)) :
    c (f i) y ∉ F ∧ c (f i) y ∉ links c f m := by
  have h : c (f i) y ∉ F ∪ links c f m := fun e =>
    hu (mem_nbr.mpr ⟨hy,fun z => hv (z ▸ mem_vert f hi),e⟩)
  simpa using h

lemma next_trail (P : Trail c S F f m) {x : V} (hx : x ∈ choices c S F f m) :
    Trail c S F (snoc f m x) (m+1) := by
  obtain ⟨a,e⟩ := mem_sdiff.mp hx
  have v := fun h => e (mem_union_left _ h)
  obtain ⟨u,d⟩ := fresh le_rfl a v (fun h => e (mem_union_right _ h))
  exact P.step a v u d

lemma Sparse.path (D : Sparse c S F s t) (hm : m+1+(t+m*s) < S.card) :
    ∃ f, Trail c S F f m := by
  induction m with
  | zero =>
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
    exact ⟨_,Trail.start c F hx⟩
  | succ m ih =>
    rw [Nat.succ_mul] at hm
    obtain ⟨f,P⟩ := ih (by omega)
    have n := D.room P
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (choices c S F f m).card by omega)
    exact ⟨_,next_trail P hx⟩

/-- If no closing vertex works, its two incident colours have to coincide
except at vertices already excluded by the path. -/
lemma collision (D : Sparse c S F s t) (P : Trail c S F f m)
    (bad : ¬ RingIn c S F (m+2)) :
    S.card ≤ (S.filter (fun y => f m ≠ y ∧ c (f 0) y ∉ F ∧ c (f m) y = c (f 0) y)).card
      + (m+1 + 2*(t+m*s)) := by
  let Y := S.filter (fun y => f m ≠ y ∧ c (f 0) y ∉ F ∧ c (f m) y = c (f 0) y)
  let N := nbr c S (F ∪ links c f m) (f 0)
  have sub : choices c S F f m ⊆ Y ∪ N := by
    intro y hy
    by_cases n : y ∈ N
    · exact mem_union_right _ n
    have a := (mem_sdiff.mp hy).1
    have v : y ∉ verts f m := fun h => (mem_sdiff.mp hy).2 (mem_union_left _ h)
    obtain ⟨u,d⟩ := fresh (Nat.zero_le m) a v n
    refine mem_union_left _ (mem_filter.mpr ⟨a,fun e => v (e ▸ mem_vert f le_rfl),u,?_⟩)
    by_contra neq
    apply bad
    apply (next_trail P hy).close
    · rwa [snoc_last,snoc_old _ _ (Nat.zero_le m), D.sym]
    rw [snoc_last,snoc_old _ _ (Nat.zero_le m), D.sym,links_snoc,mem_insert]
    exact fun h => h.elim (fun e => neq e.symm) d
  have u := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (D.used P (P.sub 0 (Nat.zero_le m))) _))
  change S.card ≤ Y.card + _
  have r := D.room P
  omega

theorem Sparse.cycle (D : Sparse c S F s t)
    (size : (2*m+4)*s + 2*t + 2*m+2 < S.card) : RingIn c S F (m+3) := by
  obtain ⟨f,P⟩ := D.path (m := m) (by nlinarith)
  by_contra bad
  let X := choices c S F f m
  let Q := fun x y => x ≠ y ∧ c (f 0) y ∉ F ∧ c x y = c (f 0) y
  have half : S.card < 2*X.card := by
    have r := D.room P
    unfold X
    nlinarith
  have lower : X.card*(2*s+1) ≤ ∑ x ∈ X, (S.filter (Q x)).card := by
    rw [← sum_const_nat (s := X) (f := fun _ => 2*s+1) (fun _ _ => rfl)]
    apply sum_le_sum
    intro x hx
    have q := collision D (next_trail P hx) bad
    rw [snoc_last,snoc_old _ _ (Nat.zero_le m)] at q
    unfold Q
    nlinarith
  have eq : (∑ x ∈ X, (S.filter (Q x)).card) =
      ∑ y ∈ S, (X.filter (fun x => Q x y)).card := by
    simp only [card_eq_sum_ones,sum_filter]
    rw [sum_comm]
  rw [eq] at lower
  have upper : (∑ y ∈ S, (X.filter (fun x => Q x y)).card) ≤ S.card*s := by
    rw [← sum_const_nat (s := S) (f := fun _ => s) (fun _ _ => rfl)]
    apply sum_le_sum
    intro y hy
    by_cases u : c (f 0) y ∈ F
    · simp [Q,u]
    apply le_trans _ (D.lim y hy _ u)
    apply card_le_card
    intro x hx
    obtain ⟨a,e,_,z⟩ := mem_filter.mp hx
    exact mem_nbr.mpr ⟨(mem_sdiff.mp a).1,e.symm,mem_singleton.mpr ((D.sym y x).trans z)⟩
  nlinarith [Nat.mul_le_mul_right s half.le]

lemma big_star {l : ℕ} (sym : ∀ x y, c x y = c y x) (bad : ¬ RingIn c S F l)
    (hl : 3 ≤ l) (hT : T ⊆ S) (ht : ∀ x ∈ T, (nbr c T F x).card ≤ t)
    (size : (2*(l-3)+4)*s + 2*t + 2*(l-3)+2 < T.card) :
    ∃ v ∈ S, ∃ r ∉ F, s < (nbr c S {r} v).card := by
  by_contra! no
  have D : Sparse c T F s t := ⟨sym,fun x hx i hi =>
    le_trans (card_le_card (filter_subset_filter _ hT)) (no x (hT hx) i hi),ht⟩
  have e := (D.cycle size).mono hT
  rw [Nat.sub_add_cancel hl] at e
  exact bad e

end ShortChain

end


/- ShortPeel.lean -/
section
/-! Control the number of low colour-degree vertices by counting incidences
between vertices and colours. All counts are integral. -/

open Finset
namespace ShortChain
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
variable {c : V → V → C} {S T : Finset V} {B F : Finset C} {b A h q : ℕ}

private noncomputable def supportV (c : V → V → C) (S : Finset V) (i : C) :=
  S.filter (fun x => i ∈ palette c S x)

private lemma vertex_cost (H : Caps c S B b A) (i : C) :
    2*mass c S {i} ≤ 3*b*(supportV c S i).card := by
  let U := supportV c S i
  have h1 : mass c S {i} ≤ U.card^2 := by
    apply le_trans _ (mass_le c U {i})
    apply card_le_card
    rintro ⟨x,y⟩ e
    obtain ⟨hx, hy, hn, hc⟩ := mem_pairs.mp e
    have he := mem_singleton.mp hc
    exact mem_pairs.mpr ⟨mem_filter.mpr ⟨hx, mem_image.mpr ⟨y,mem_erase.mpr ⟨hn.symm,hy⟩,he⟩⟩,
      mem_filter.mpr ⟨hy,mem_image.mpr ⟨x,mem_erase.mpr ⟨hn,hx⟩,(H.sym y x).trans he⟩⟩, hn, hc⟩
  have h2 : mass c S {i} ≤ 2*b^2 := (H.all i).trans (Nat.mul_le_mul_left _ H.sq)
  change 2*mass c S {i} ≤ 3*b*U.card
  rcases le_total (2*U.card) (3*b) with hl|hl
  · nlinarith only [h1, Nat.mul_le_mul_right U.card hl]
  · nlinarith only [h2, Nat.mul_le_mul_left b hl, Nat.zero_le (b^2)]

private lemma supports_cost (I : Finset C)
    (hc : ∀ x ∈ S, (palette c S x).card ≤ q) :
    (∑ i ∈ I, (supportV c S i).card) ≤ S.card*q := by
  calc
    _ = ∑ x ∈ S, (I.filter fun i => i ∈ palette c S x).card := by
      simp only [supportV, card_eq_sum_ones, sum_filter]
      rw [sum_comm]
    _ ≤ ∑ _x ∈ S, q := by
      apply sum_le_sum
      intro x hx
      apply le_trans _ (hc x hx)
      exact card_le_card fun _ hi => (mem_filter.mp hi).2
    _ = _ := by simp

lemma low (H : Caps c S B b A) {q : ℕ} (hT : T ⊆ S)
    (h : ∀ x ∈ T, (palette c T x).card ≤ q) : 2*T.card ≤ 2+3*q*b := by
  let I := T.biUnion (palette c T)
  have hm : mass c T I = T.card*(T.card-1) := by
    rw [mass_rows]
    apply sum_const_nat
    intro x hx
    have he : nbr c T I x = T.erase x := by
      ext y
      rw [mem_nbr, mem_erase]
      exact ⟨fun a => ⟨a.2.1.symm,a.1⟩, fun a =>
        ⟨a.2,a.1.symm,mem_biUnion.mpr ⟨x,hx,mem_image_of_mem _ (mem_erase.mpr a)⟩⟩⟩
    rw [he, card_erase_of_mem hx]
  have he : T.card*(2*(T.card-1)) ≤ T.card*(3*q*b) := by
    calc
      _ = 2*mass c T I := by rw [hm]; ring
      _ = ∑ i ∈ I, 2*mass c T {i} := by rw [mass_sum, mul_sum]
      _ ≤ ∑ i ∈ I, 3*b*(supportV c T i).card :=
        sum_le_sum fun i _ => vertex_cost (H.sub hT Subset.rfl) i
      _ ≤ 3*b*(T.card*q) := by rw [← mul_sum]; exact Nat.mul_le_mul_left _ (supports_cost I h)
      _ = _ := by ring
  by_cases hz : T.card = 0
  · omega
  · have := Nat.le_of_mul_le_mul_left he (by omega)
    omega


private lemma outside {x : V} (hx : x ∈ S \ core c S F q) :
    (palette c S x).card ≤ q + F.card := by
  obtain ⟨hxs,hxc⟩ := mem_sdiff.mp hx
  have he : (palette c S x \ F).card ≤ q := le_of_not_gt fun hgt =>
    hxc (mem_filter.mpr ⟨hxs,hgt⟩)
  exact (card_le_card_sdiff_add_card (s := palette c S x) (t := F)).trans
    (Nat.add_le_add_right he _)

lemma core_loss (H : Caps c S B b A) (hh : 3 ≤ h) (hF : F.card ≤ h) :
    S.card ≤ (core c S F (2*h)).card + 5*h*b := by
  let K := core c S F (2*h)
  let T := S \ K
  have hs : T ⊆ S := sdiff_subset
  have hT : ∀ x ∈ T, (palette c T x).card ≤ 3*h := by
    intro x hx
    have hm : palette c T x ⊆ palette c S x := by
      apply image_mono
      exact fun y hy => mem_erase.mpr ⟨(mem_erase.mp hy).1,hs (mem_erase.mp hy).2⟩
    exact (card_le_card hm).trans ((outside hx).trans (by omega))
  have hv : T.card + K.card = S.card :=
    card_sdiff_add_card_eq_card (show K ⊆ S from filter_subset _ _)
  have hl := low H hs hT
  have hb := H.pos
  change S.card ≤ K.card + 5*h*b
  nlinarith only [hv, hl, Nat.mul_le_mul hh hb]

private lemma row_cost (H : Caps c S B b A) {x : V} (hx : x ∈ S) :
    (nbr c S B x).card ≤ (palette c S x).card*b := by
  let I := palette c S x ∩ B
  have ht : (nbr c S B x : Set V).MapsTo (c x) I := by
    intro y hy
    obtain ⟨hs,hn,hc⟩ := mem_nbr.mp hy
    exact mem_inter.mpr ⟨mem_image_of_mem _ (mem_erase.mpr ⟨hn.symm,hs⟩),hc⟩
  rw [card_eq_sum_card_fiberwise ht]
  calc
    _ ≤ ∑ _i ∈ I, b := by
      apply sum_le_sum
      intro i hi
      apply le_trans _ (degree_bound H.sym hx (H.small i (mem_inter.mp hi).2))
      apply card_le_card
      intro y hy
      obtain ⟨hy,he⟩ := mem_filter.mp hy
      obtain ⟨hs,hn,_⟩ := mem_nbr.mp hy
      exact mem_nbr.mpr ⟨hs,hn,mem_singleton.mpr he⟩
    _ = I.card * b := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (card_le_card inter_subset_left)

lemma peel (H : Caps c S B b A) (hh : 3 ≤ h) (T : Finset V) (ht : T ⊆ S) :
    mass c T B ≤ mass c (core c T ∅ (2*h)) B + 40*h^2*b^2 := by
  let K := core c T ∅ (2*h)
  have HK : K ⊆ T := filter_subset _ _
  have HT := H.sub ht (show B ⊆ B from Subset.rfl)
  have hc : (T \ K).card ≤ 5*h*b := by
    rw [card_sdiff HK]
    exact Nat.sub_le_iff_le_add'.mpr (core_loss HT hh (by simp))
  apply (mass_drop H.sym B HK).trans
  apply Nat.add_le_add_left
  calc
    _ ≤ 2 * ∑ _x ∈ T \ K, 2*h*b := by
      apply Nat.mul_le_mul_left
      apply sum_le_sum
      intro x hx
      apply (row_cost HT (mem_sdiff.mp hx).1).trans
      apply Nat.mul_le_mul_right
      simpa only [card_empty, Nat.add_zero] using outside hx
    _ = 2 * ((T \ K).card * (2*h*b)) := by simp
    _ ≤ 2 * (5*h*b * (2*h*b)) := by gcongr
    _ = 20*h^2*b^2 := by ring
    _ ≤ 40*h^2*b^2 := by gcongr; omega

end ShortChain

end


/- ShortReturn.lean -/
section
/-! Extend a path through successive layers of the red neighbourhood.
The red edge is reserved until the last step. -/
set_option linter.unusedSectionVars false
open Finset
namespace ShortChain
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T X Y : Finset V} {B F : Finset C} {b A h : ℕ} {c : V → V → C}

variable {u v y : V} {r : C} {f : ℕ → V} {m j : ℕ}

noncomputable def deep (c : V → V → C) (R : Finset V) (F : Finset C) (h : ℕ) : ℕ → Finset V :=
  Nat.rec (motive := fun _ => Finset V) R (fun _ U => core c U F (2*h))

lemma deep_sub (c : V → V → C) (R : Finset V) (F : Finset C) (h j : ℕ) :
    deep c R F h j ⊆ R := by
  induction j with
  | zero => exact Subset.rfl
  | succ j ih => exact (filter_subset _ _).trans ih

lemma deep_loss (H : Caps c S B b A) (hh : 3 ≤ h) (hF : F.card ≤ h) (j : ℕ) :
    S.card ≤ (deep c S F h j).card + j*(5*h*b) := by
  induction j with
  | zero => simp [deep]
  | succ j ih =>
    have z := core_loss (H.sub (deep_sub c S F h j) Subset.rfl) hh hF
    rw [show deep c S F h (j+1) = core c (deep c S F h j) F (2*h) from rfl,Nat.succ_mul j]
    omega

lemma step_out (x : f m ∈ core c T F (2*h))
    (size : m+1 ≤ h) (r : C) :
    ∃ z ∈ T, z ∉ verts f m ∧ c (f m) z ∉ F ∧ c (f m) z ∉ links c f m ∧ c (f m) z ≠ r := by
  have many := (mem_filter.mp x).2
  let E := (verts f m).image (c (f m)) ∪ insert r (links c f m)
  have few : E.card ≤ 2*h := by
    apply (card_union_le _ _).trans
    have a := (card_image_le (s := verts f m) (f := c (f m))).trans (verts_le f m)
    have d := card_insert_le r (links c f m)
    have e := links_le c f m
    omega
  obtain ⟨i,hi,out⟩ := not_subset.mp (show ¬ palette c T (f m) \ F ⊆ E from
    fun e => (not_le_of_gt many) ((card_le_card e).trans few))
  obtain ⟨a,b⟩ := mem_sdiff.mp hi
  obtain ⟨z,hz,rfl⟩ := mem_image.mp a
  exact ⟨z,(mem_erase.mp hz).2,fun w => out (mem_union_left _ (mem_image_of_mem _ w)),b,
    fun w => out (mem_union_right _ (mem_insert_of_mem w)),
    fun e => out (mem_union_right _ (mem_insert.mpr (Or.inl e)))⟩

lemma return_path (sym : ∀ x y, c x y = c y x) (p : Trail c S F f m)
    (endpt : f m ∈ deep c (nbr c S {r} (f 0)) F h j)
    (size : m+j+1 ≤ h) (hr : r ∉ F) (free : r ∉ links c f m) :
    RingIn c S F (m+j+1) := by
  induction j generalizing f m with
  | zero =>
    have e := mem_singleton.mp (mem_nbr.mp endpt).2.2
    apply p.close
    · rwa [sym,e]
    · rwa [sym,e]
  | succ j ih =>
    change f m ∈ core c (deep c (nbr c S {r} (f 0)) F h j) F (2*h) at endpt
    obtain ⟨z,hz,hv,hf,hl,ne⟩ := step_out (f := f) (m := m) endpt (by omega) r
    have az := (mem_nbr.mp (deep_sub _ _ _ _ _ hz)).1
    rw [show m+(j+1)+1 = m+1+j+1 by omega]
    apply ih (p.step az hv hf hl)
    · rw [snoc_last,snoc_old _ _ (Nat.zero_le m)]; exact hz
    · omega
    · rw [links_snoc,mem_insert]; exact fun d => d.elim (Ne.symm ne) free

lemma seed (hv : v ∈ S) (hu : u ∈ S) (hvu : v ≠ u)
    (hd : c v u ∉ F) (hy : y ∈ S) (hvy : v ≠ y) (huy : u ≠ y)
    (he : c u y ∉ F) (hne : c u y ≠ c v u) :
    ∃ f, Trail c S F f 2 ∧ f 0 = v ∧ f 2 = y ∧
      links c f 2 = {c u y, c v u} ∧ verts f 2 = {y,u,v} := by
  have p := Trail.start c F hv
  have q := p.step (x := u) hu (by simp [verts,Ne.symm hvu]) hd (by simp [links])
  have w := q.step (x := y) hy
    (by rw [verts_snoc]; simp [verts,Ne.symm hvy,Ne.symm huy]) he
    (by rw [links_snoc,snoc_last]; simp [links,hne])
  refine ⟨_,w,rfl,rfl,?_,?_⟩
  · rw [links_snoc,links_snoc]; simp [links]
  · rw [verts_snoc,verts_snoc]; simp [verts]

lemma return_forced {l : ℕ} (sym : ∀ x y, c x y = c y x)
    (bad : ¬ RingIn c S F l) (hl : 3 ≤ l) (lh : l ≤ h)
    (hv : v ∈ S) (hu : u ∈ S) (hvu : v ≠ u)
    (hr : r ∉ F) (hd : c v u ∉ F) (hne : c v u ≠ r)
    (hy : y ∈ deep c (nbr c S {r} v) F h (l-3)) :
    c u y ∈ insert r F ∨ c u y = c v u := by
  by_contra! no
  obtain ⟨a,e,d⟩ := mem_nbr.mp (deep_sub _ _ _ _ _ hy)
  have ne : u ≠ y := fun z => hne (z.symm ▸ mem_singleton.mp d)
  obtain ⟨f,p,z,w,g,_⟩ := seed hv hu hvu hd a e ne
    (fun h => no.1 (mem_insert_of_mem h)) no.2
  have endpt : f 2 ∈ deep c (nbr c S {r} (f 0)) F h (l-3) := by rwa [z,w]
  have free : r ∉ links c f 2 := by
    rw [g,mem_insert,mem_singleton]
    exact fun t => t.elim (fun i => no.1 (mem_insert.mpr (Or.inl i.symm))) (Ne.symm hne)
  have P := return_path sym p endpt (by omega) hr free
  rw [show 2+(l-3)+1 = l by omega] at P
  exact bad P

noncomputable def oddSet (c : V → V → C) (S : Finset V) (v u : V) (r : C) :=
  (nbr c S {r} v).filter fun y => c u y ≠ r ∧ c u y ≠ c v u

lemma square_low (sym : ∀ x y, c x y = c y x) (bad : ¬ RingIn c S ∅ 4)
    (hv : v ∈ S) (hu : u ∈ S) (hvu : v ≠ u) (hne : c v u ≠ r)
    (hy : y ∈ oddSet c S v u r) : (palette c (oddSet c S v u r) y).card ≤ 3 := by
  obtain ⟨hy',a,b⟩ := mem_filter.mp hy
  obtain ⟨ys,vy,d⟩ := mem_nbr.mp hy'
  have uy : u ≠ y := fun z => hne (z.symm ▸ mem_singleton.mp d)
  obtain ⟨f,p,z,w,g,t⟩ := seed hv hu hvu (F := ∅) (by simp) ys vy uy (by simp) b
  have sub : palette c (oddSet c S v u r) y ⊆ insert r (links c f 2) := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    obtain ⟨xy,xo⟩ := mem_erase.mp hx
    obtain ⟨xs,vx,cx⟩ := mem_nbr.mp (mem_filter.mp xo).1
    have ux : u ≠ x := fun q => hne (q.symm ▸ mem_singleton.mp cx)
    by_contra out
    rw [mem_insert,not_or] at out
    have ex := p.step xs (by rw [t];simp [xy,Ne.symm ux,Ne.symm vx]) (by simp)
      (by rw [w];exact out.2)
    apply bad
    apply ex.close (by simp)
    rw [links_snoc,snoc_last,snoc_old _ _ (by decide : 0 ≤ 2),z,w,sym x v,
      mem_singleton.mp cx,g]
    simp [Ne.symm a,Ne.symm hne,Ne.symm out.1]
  exact (card_le_card sub).trans ((card_insert_le _ _).trans
    (Nat.add_le_add_right (links_le c f 2) 1))

end ShortChain

end


/- ShortDouble.lean -/
section
/-! Account for small edges marked at both ends and orient the remainder
towards an endpoint where the edge colour is unmarked. -/

open Finset
namespace ShortChain

variable {V C : Type*} [DecidableEq V] [DecidableEq C]
variable {c : V → V → C} {S : Finset V} {B : Finset C}
variable {D : V → Finset C} {b A q : ℕ}

noncomputable def doubleMass (c : V → V → C) (S : Finset V) (B : Finset C)
    (D : V → Finset C) :=
  ((pairs c S B).filter fun e => c e.1 e.2 ∈ D e.1 ∧ c e.1 e.2 ∈ D e.2).card

noncomputable def targets (c : V → V → C) (S : Finset V) (B : Finset C)
    (D : V → Finset C) (v : V) :=
  (nbr c S B v).filter fun u => c v u ∉ D u

private lemma double_cost {n m e : ℕ} {a : ℕ} (hb : 1 ≤ b) (ns : n^2*a ≤ b^4)
    (h₁ : e ≤ m^2) (h₂ : e ≤ 2*a) : n*e ≤ 2*b^2*m := by
  rcases le_total (n*m) (b^2) with h | h
  · calc
      _ ≤ n*m^2 := Nat.mul_le_mul_left _ h₁
      _ = n*m*m := by ring
      _ ≤ b^2*m := Nat.mul_le_mul_right _ h
      _ ≤ _ := by rw [mul_assoc]; omega
  · have h' : n*a ≤ b^2*m := by
      refine Nat.le_of_mul_le_mul_left ?_ (show 0 < b^2 from pow_pos hb _)
      calc
        _ ≤ n*m*(n*a) := Nat.mul_le_mul_right _ h
        _ = n^2*a*m := by ring
        _ ≤ b^4*m := Nat.mul_le_mul_right _ ns
        _ = _ := by ring
    linarith only [h', Nat.mul_le_mul_left n h₂]

theorem double_bound (H : Caps c S B b A) (size : ∀ v, (D v).card ≤ q)
    {a : ℕ} (tiny : ∀ i ∈ B, mass c S {i} ≤ 2*a) (ns : S.card^2*a ≤ b^4) : doubleMass c S B D ≤ 4*q*b^2 := by
  by_cases hz : S.card = 0
  · simp [card_eq_zero.mp hz, doubleMass, pairs]
  let U := fun i : C => S.filter fun v => i ∈ D v
  have hU : (∑ i ∈ B, (U i).card) ≤ S.card*q := by
    calc
      _ = ∑ v ∈ S, (B.filter fun i => i ∈ D v).card := by
        simp only [U, card_eq_sum_ones, sum_filter]
        rw [sum_comm]
      _ ≤ ∑ _v ∈ S, q := by
        apply sum_le_sum
        intro v _
        exact (card_le_card fun _ hi => (mem_filter.mp hi).2).trans (size v)
      _ = _ := by simp
  let E := (pairs c S B).filter fun e => c e.1 e.2 ∈ D e.1 ∧ c e.1 e.2 ∈ D e.2
  have hE : (E : Set (V × V)).MapsTo (fun e => c e.1 e.2) B := by
    rintro ⟨x,y⟩ h
    exact (mem_pairs.mp (mem_filter.mp h).1).2.2.2
  have hmass : E.card ≤ ∑ i ∈ B, mass c (U i) {i} := by
    rw [card_eq_sum_card_fiberwise hE]
    apply sum_le_sum
    intro i _
    apply card_le_card
    rintro ⟨x,y⟩ h
    obtain ⟨hxy, hi⟩ := mem_filter.mp h
    obtain ⟨hp, hx, hy⟩ := mem_filter.mp hxy
    obtain ⟨xs, ys, ne, _⟩ := mem_pairs.mp hp
    subst i
    exact mem_pairs.mpr ⟨mem_filter.mpr ⟨xs,hx⟩, mem_filter.mpr ⟨ys,hy⟩, ne, mem_singleton_self _⟩
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.pos_of_ne_zero hz)
  calc
    _ ≤ S.card * ∑ i ∈ B, mass c (U i) {i} := Nat.mul_le_mul_left _ hmass
    _ ≤ ∑ i ∈ B, 2*b^2*(U i).card := by
      rw [mul_sum]
      apply sum_le_sum
      intro i hi
      exact double_cost H.pos ns (mass_le c (U i) {i})
        ((mass_mono (filter_subset _ S) Subset.rfl).trans (tiny i hi))
    _ ≤ 2*b^2*(S.card*q) := by rw [← mul_sum]; exact Nat.mul_le_mul_left _ hU
    _ = S.card * (2*q*b^2) := by ring
    _ ≤ _ := by gcongr; omega

theorem targets_cover (H : Caps c S B b A) (D : V → Finset C) :
    mass c S B ≤ doubleMass c S B D + 2*∑ v ∈ S, (targets c S B D v).card := by
  let E := (pairs c S B).filter fun e => c e.1 e.2 ∈ D e.1 ∧ c e.1 e.2 ∈ D e.2
  let L := (pairs c S B).filter fun e => c e.1 e.2 ∉ D e.1
  let R := (pairs c S B).filter fun e => c e.1 e.2 ∉ D e.2
  have hsub : pairs c S B ⊆ E ∪ (L ∪ R) := by
    rintro ⟨x,y⟩ h
    by_cases hx : c x y ∈ D x
    · by_cases hy : c x y ∈ D y
      · exact mem_union_left _ (mem_filter.mpr ⟨h,hx,hy⟩)
      · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨h,hy⟩))
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨h,hx⟩))
  have hswap : L.card = R.card := by
    apply card_bijective Prod.swap (Equiv.prodComm V V).bijective
    rintro ⟨x,y⟩
    simp only [L, R, mem_filter, mem_pairs, Prod.swap_prod_mk]
    rw [H.sym x y, ne_comm, and_left_comm (a := x ∈ S) (b := y ∈ S)]
  have hrows : R.card = ∑ v ∈ S, (targets c S B D v).card := by
    simp only [R, targets, pairs, nbr, card_eq_sum_ones, sum_filter, sum_product]
  apply (card_le_card hsub).trans
  apply (card_union_le _ _).trans
  apply Nat.add_le_add_left
  apply (card_union_le _ _).trans
  rw [hswap, hrows, two_mul]

end ShortChain

end


/- ShortListBound.lean -/
section
/-!
# Short colour lists with exceptional pairs

An ordinary pair has its colour on both endpoint lists. For a colour
listed at m vertices we count at most 2bm ordered pairs, using both the
global cap and the number of available endpoints. Each exceptional pair
is charged to a vertex which lists the other endpoint as exceptional.
-/

open Finset
namespace ShortChain
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T : Finset V} {c : V → V → C} {B : Finset C} {b A q d : ℕ}

theorem sparse_lists (H : Caps c S B b A) (sub : T ⊆ S)
    (L : V → Finset C) (E : V → Finset V)
    (size : ∀ y ∈ T, (L y).card ≤ q) (few : ∀ y ∈ T, (E y).card ≤ d)
    (hit : ∀ y ∈ T, ∀ z ∈ T, y ≠ z → z ∉ E y → y ∉ E z → c y z ∈ L y) :
    T.card ≤ 1 + 2*d + 2*q*b := by
  by_cases hz : T.card = 0
  · omega
  let I := T.biUnion L
  let U := fun i : C => T.filter fun y => i ∈ L y
  let P := I.biUnion fun i => pairs c (U i) {i}
  let X := T.biUnion fun y => (E y).image (Prod.mk y)
  let D := T.image fun y => (y,y)
  have listed : (∑ i ∈ I, (U i).card) ≤ T.card*q := by
    calc
      _ = ∑ y ∈ T, (I.filter fun i => i ∈ L y).card := by
        simp only [U,card_eq_sum_ones,sum_filter]
        rw [sum_comm]
      _ ≤ ∑ _y ∈ T, q := by
        apply sum_le_sum
        intro y hy
        exact (card_le_card fun _ hi => (mem_filter.mp hi).2).trans (size y hy)
      _ = _ := by simp
  have ordinary : P.card ≤ 2*b*(T.card*q) := by
    calc
      _ ≤ ∑ i ∈ I, mass c (U i) {i} := card_biUnion_le
      _ ≤ ∑ i ∈ I, 2*b*(U i).card := by
        apply sum_le_sum
        intro i _
        rcases le_total (U i).card b with h|h
        · nlinarith only [mass_le c (U i) {i}, Nat.mul_le_mul_right (U i).card h,
            Nat.zero_le (b*(U i).card)]
        · have cap := (H.sub ((filter_subset _ T).trans sub : U i ⊆ S) Subset.rfl).all i
          nlinarith only [cap,H.sq,Nat.mul_le_mul_left b h]
      _ ≤ _ := by rw [← mul_sum]; exact Nat.mul_le_mul_left _ listed
  have exceptional : X.card ≤ T.card*d :=
    card_biUnion_le_card_mul T _ d fun y hy => card_image_le.trans (few y hy)
  have cover : T ×ˢ T ⊆ D ∪ (X ∪ X.image Prod.swap) ∪ P := by
    rintro ⟨y,z⟩ hyz
    obtain ⟨hy,hz⟩ := mem_product.mp hyz
    by_cases eq : y = z
    · subst z
      exact mem_union_left _ (mem_union_left _ (mem_image_of_mem _ hy))
    by_cases yz : z ∈ E y
    · exact mem_union_left _ (mem_union_right _ (mem_union_left _
        (mem_biUnion.mpr ⟨y,hy,mem_image_of_mem _ yz⟩)))
    by_cases zy : y ∈ E z
    · have h : (z,y) ∈ X := mem_biUnion.mpr ⟨z,hz,mem_image_of_mem _ zy⟩
      exact mem_union_left _ (mem_union_right _ (mem_union_right _
        (mem_image.mpr ⟨(z,y),h,rfl⟩)))
    have a := hit y hy z hz eq yz zy
    have e : c y z ∈ L z := by rw [H.sym y z]; exact hit z hz y hy (Ne.symm eq) zy yz
    exact mem_union_right _ (mem_biUnion.mpr ⟨c y z,mem_biUnion.mpr ⟨y,hy,a⟩,
      mem_pairs.mpr ⟨mem_filter.mpr ⟨hy,a⟩,mem_filter.mpr ⟨hz,e⟩,eq,mem_singleton_self _⟩⟩)
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.pos_of_ne_zero hz)
  calc
    T.card*T.card = (T ×ˢ T).card := (card_product _ _).symm
    _ ≤ _ := card_le_card cover
    _ ≤ T.card + (T.card*d + T.card*d) + 2*b*(T.card*q) := by
      apply (card_union_le _ _).trans
      refine Nat.add_le_add ?_ ordinary
      apply (card_union_le _ _).trans
      refine Nat.add_le_add card_image_le ?_
      exact (card_union_le _ _).trans
        (Nat.add_le_add exceptional (card_image_le.trans exceptional))
    _ = T.card * (1 + 2*d + 2*q*b) := by ring

end ShortChain

end


/- ShortConnect.lean -/
section
/-!
# ShortChain paths with both endpoints prescribed

A small-colour neighbour of the terminal vertex is useful if it can
always complete a path in two steps. The exceptions have short lists
which cover both ends of almost every pair. Peeling the useful vertices
then gives room for a path of the desired length.
-/

open Finset
namespace ShortChain
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T Y U : Finset V} {c : V → V → C} {B : Finset C} {b A h : ℕ} {v w : V}

noncomputable def bridgeRate (h : ℕ) : ℕ := 5*h*h + 6*h + 12

/-- Robust two-step completion through a specified set of intermediate vertices. -/
def FinishAt (c : V → V → C) (T : Finset V) (w : V) (h : ℕ) (y : V) : Prop :=
  ∀ (U : Finset V) (F : Finset C), U.card ≤ h → F.card ≤ h →
    ∃ x ∈ T, x ∉ U ∧ c y x ∉ F ∧ c w x ∉ F ∧ c y x ≠ c w x

private lemma bridge_list (H : Caps c S B b A) (hw : w ∈ S) (F : Finset C)
    (few : F.card ≤ h) : (nbr c S (B ∩ F) w).card ≤ h*b := by
  let g := fun i => nbr c S {i} w
  have sub : nbr c S (B ∩ F) w ⊆ (B ∩ F).biUnion g := by
    intro x hx
    obtain ⟨hs,ne,hi⟩ := mem_nbr.mp hx
    exact mem_biUnion.mpr ⟨_,hi,mem_nbr.mpr ⟨hs,ne,mem_singleton_self _⟩⟩
  apply (card_le_card sub).trans
  exact (card_biUnion_le_card_mul _ g _ (fun i hi =>
    degree_bound H.sym hw (H.small i (mem_inter.mp hi).1))).trans
    (Nat.mul_le_mul_right _ ((card_le_card inter_subset_right).trans few))

lemma bridge_bad (H : Caps c S B b A) (hw : w ∈ S)
    (sub : Y ⊆ nbr c S B w)
    (bad : ∀ y ∈ Y, ¬ FinishAt c (nbr c S B w) w h y) :
    Y.card ≤ 1 + 2*(h + h*b + b) + 2*h*b := by
  have block (y : V) : ∃ (U : Finset V) (F : Finset C),
      U.card ≤ h ∧ F.card ≤ h ∧ (y ∈ Y → ∀ x ∈ nbr c S B w, x ∉ U →
        c w x ∉ F → c y x ≠ c w x → c y x ∈ F) := by
    by_cases hy : y ∈ Y
    · have nope := bad y hy
      unfold FinishAt at nope
      push_neg at nope
      obtain ⟨U,F,hu,hf,fail⟩ := nope
      refine ⟨U,F,hu,hf,fun _ x hx out free ne => ?_⟩
      by_contra unused
      exact ne (fail x hx out unused free)
    · exact ⟨∅,∅,by simp,by simp,fun e => (hy e).elim⟩
  choose U F hit using block
  let E := fun y => U y ∪ nbr c S (B ∩ F y) w ∪ nbr c S {c w y} y
  have incl : Y ⊆ S := fun _ hy => (mem_nbr.mp (sub hy)).1
  refine sparse_lists H incl F E (fun y _ => (hit y).2.1) ?_ ?_
  · intro y hy
    exact (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
      (Nat.add_le_add (hit y).1 (bridge_list H hw _ (hit y).2.1)))
      (degree_bound H.sym (incl hy) (H.small _ (mem_nbr.mp (sub hy)).2.2)))
  · intro y hy z hz ne yz zy
    obtain ⟨zs,wz,col⟩ := mem_nbr.mp (sub hz)
    apply (hit y).2.2 hy z (sub hz)
    · exact fun e => yz (mem_union_left _ (mem_union_left _ e))
    · exact fun e => yz (mem_union_left _ (mem_union_right _
        (mem_nbr.mpr ⟨zs,wz,mem_inter.mpr ⟨col,e⟩⟩)))
    · exact fun e => zy (mem_union_right _ (mem_nbr.mpr
        ⟨incl hy,ne.symm,mem_singleton.mpr ((H.sym z y).trans e)⟩))

end ShortChain

end


/- ShortBlocks.lean -/
section
namespace ShortChain

/-- At each centre, every rainbow triangle meets one of its listed
outer vertices or uses one of its listed colours. -/
structure Blocks {V C : Type*} (c : V → V → C) (S : Finset V) (q : ℕ)
    (X : V → Finset V) (D : V → Finset C) : Prop where
  xv : ∀ v, (X v).card ≤ q
  dc : ∀ v, (D v).card ≤ q
  hit : ∀ v ∈ S, ∀ u ∈ S, ∀ y ∈ S,
    v ≠ u → v ≠ y → u ≠ y →
    c v u ≠ c v y → c v u ≠ c u y → c v y ≠ c u y →
    u ∈ X v ∨ y ∈ X v ∨ c v u ∈ D v ∨ c v y ∈ D v ∨ c u y ∈ D v

end ShortChain

end


/- ShortWindmill.lean -/
section
/-!
# ShortChain windmills and local transversals

A blade is a triangle with a prescribed centre. Mark the two other
vertices in the left summand and the three colours in the right one.
Disjointness of these sets imposes both kinds of distinctness globally.
-/

open Finset
namespace ShortChain

variable {V C : Type*} {S T : Finset V} {c : V → V → C}
  {t : ℕ} {v : V} {p : V × V}

/-- The two outer vertices and three colours of a triangle are distinct
within their respective types. Neither outer vertex is the centre. -/
structure Blade (c : V → V → C) (S : Finset V) (v : V) (p : V × V) : Prop where
  left : p.1 ∈ S
  right : p.2 ∈ S
  vl : v ≠ p.1
  vr : v ≠ p.2
  lr : p.1 ≠ p.2
  spokes : c v p.1 ≠ c v p.2
  first : c v p.1 ≠ c p.1 p.2
  second : c v p.2 ≠ c p.1 p.2

noncomputable def marks (c : V → V → C) (v : V) (p : V × V) : Finset (V ⊕ C) := by
  classical
  exact {Sum.inl p.1, Sum.inl p.2, Sum.inr (c v p.1),
    Sum.inr (c v p.2), Sum.inr (c p.1 p.2)}

theorem Blade.five (h : Blade c S v p) : (marks c v p).card = 5 := by
  classical
  simp [marks, h.lr, h.spokes, h.first, h.second]

/-- A packing with specified centre. Its membership in S is imposed by Fan. -/
def FanAt (c : V → V → C) (S : Finset V) (v : V) (t : ℕ) : Prop :=
  ∃ f : Fin t → V × V, (∀ i, Blade c S v (f i)) ∧
    ∀ i j, i ≠ j → Disjoint (marks c v (f i)) (marks c v (f j))

/-- A non-induced copy of t triangles sharing just the centre, with
all 3t edge colours different. No condition is placed on other edges. -/
def Fan (c : V → V → C) (S : Finset V) (t : ℕ) : Prop :=
  ∃ v ∈ S, FanAt c S v t

theorem Fan.mono (h : Fan c S t) (sub : S ⊆ T) : Fan c T t := by
  obtain ⟨v,hv,f,H,d⟩ := h
  exact ⟨v,sub hv,f,fun i =>
    { H i with left := sub (H i).left, right := sub (H i).right },d⟩

/-- At one centre, butterfly avoidance is exactly intersection of
every pair of five-element sets. -/
theorem butterfly_iff :
    ¬ FanAt c S v 2 ↔ ∀ p, Blade c S v p → ∀ r, Blade c S v r →
      ∃ z, z ∈ marks c v p ∧ z ∈ marks c v r := by
  constructor
  · intro bad p hp r hr
    by_contra hb
    have d : Disjoint (marks c v p) (marks c v r) :=
      disjoint_left.mpr (fun z hz hz' => hb ⟨z,hz,hz'⟩)
    apply bad
    refine ⟨fun i => if i = 0 then p else r,?_,?_⟩
    · intro i
      dsimp only
      split <;> assumption
    intro i j ne
    have two : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
    rcases two i with rfl|rfl <;> rcases two j with rfl|rfl
    · exact (ne rfl).elim
    · exact d
    · exact d.symm
    · exact (ne rfl).elim
  · rintro h ⟨f,b,d⟩
    obtain ⟨_,a,e⟩ := h _ (b 0) _ (b 1)
    exact disjoint_left.mp (d 0 1 (by decide)) a e

private theorem extend_fan {f : Fin t → V × V} (b : ∀ i, Blade c S v (f i))
    (d : ∀ i j, i ≠ j → Disjoint (marks c v (f i)) (marks c v (f j)))
    (hp : Blade c S v p) (clean : ∀ i, Disjoint (marks c v p) (marks c v (f i))) :
    FanAt c S v (t+1) := by
  let g : Fin (t+1) → V × V := Fin.cases p f
  refine ⟨g,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact hp
    | succ j => simpa [g] using b j
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact fun h => (h rfl).elim
  · rename_i j
    intro _
    simpa [g] using clean j
  · rename_i i
    intro _
    simpa [g] using (clean i).symm
  · rename_i i j
    intro h
    simpa [g] using d i j (fun eq => h (congrArg Fin.succ eq))

private theorem cover_centre (bad : ¬ FanAt c S v t) :
    ∃ (X : Finset V) (D : Finset C), X.card ≤ 2*(t-1) ∧ D.card ≤ 3*(t-1) ∧
      ∀ p, Blade c S v p → p.1 ∈ X ∨ p.2 ∈ X ∨ c v p.1 ∈ D ∨
        c v p.2 ∈ D ∨ c p.1 p.2 ∈ D := by
  classical
  induction t with
  | zero =>
    exfalso
    exact bad ⟨Fin.elim0,fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ t ih =>
    by_cases a : FanAt c S v t
    · obtain ⟨f,b,d⟩ := a
      let L := fun i => ({(f i).1,(f i).2} : Finset V)
      let R := fun i => ({c v (f i).1,c v (f i).2,c (f i).1 (f i).2} : Finset C)
      let X := univ.biUnion L
      let D := univ.biUnion R
      refine ⟨X,D,?_,?_,?_⟩
      · apply (card_biUnion_le_card_mul univ L 2 ?_).trans
        · simp [mul_comm]
        intro i _
        simp [L,(b i).lr]
      · apply (card_biUnion_le_card_mul univ R 3 ?_).trans
        · simp [mul_comm]
        intro i _
        simp [R,(b i).spokes,(b i).first,(b i).second]
      intro p hp
      by_contra! no
      apply bad
      apply extend_fan b d hp
      intro i
      have hL : L i ⊆ X := fun z hz => mem_biUnion.mpr ⟨i,mem_univ i,hz⟩
      have hR : R i ⊆ D := fun z hz => mem_biUnion.mpr ⟨i,mem_univ i,hz⟩
      apply disjoint_left.mpr
      intro z hz he
      simp only [marks,mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl|rfl|rfl|rfl
      · exact no.1 (hL (by simpa [L,marks] using he))
      · exact no.2.1 (hL (by simpa [L,marks] using he))
      · exact no.2.2.1 (hR (by simpa [R,marks] using he))
      · exact no.2.2.2.1 (hR (by simpa [R,marks] using he))
      · exact no.2.2.2.2 (hR (by simpa [R,marks] using he))
    obtain ⟨X,D,xv,dc,h⟩ := ih a
    exact ⟨X,D,by omega,by omega,h⟩

/-- A maximal packing of fewer than t blades at each centre supplies
a local list of at most 2(t-1) vertices and 3(t-1) colours. -/
theorem fan_transversals (bad : ¬ Fan c S t) :
    ∃ (X : V → Finset V) (D : V → Finset C),
      (∀ v, (X v).card ≤ 2*(t-1)) ∧ (∀ v, (D v).card ≤ 3*(t-1)) ∧
      ∀ v ∈ S, ∀ p, Blade c S v p → p.1 ∈ X v ∨ p.2 ∈ X v ∨ c v p.1 ∈ D v ∨
        c v p.2 ∈ D v ∨ c p.1 p.2 ∈ D v := by
  classical
  have each (v : V) : ∃ (X : Finset V) (D : Finset C),
      X.card ≤ 2*(t-1) ∧ D.card ≤ 3*(t-1) ∧
      ∀ _ : v ∈ S, ∀ p, Blade c S v p → p.1 ∈ X ∨ p.2 ∈ X ∨ c v p.1 ∈ D ∨
        c v p.2 ∈ D ∨ c p.1 p.2 ∈ D := by
    by_cases h : v ∈ S
    · obtain ⟨X,D,a,b,f⟩ := cover_centre (c := c) (v := v) (t := t) (S := S)
        (fun q => bad ⟨v,h,q⟩)
      exact ⟨X,D,a,b,fun _ => f⟩
    exact ⟨∅,∅,by simp,by simp,fun hv => (h hv).elim⟩
  choose X D h using each
  exact ⟨X,D,fun v => (h v).1, fun v => (h v).2.1, fun v => (h v).2.2⟩

theorem fan_blocks (bad : ¬ Fan c S t) (ht : 1 ≤ t) :
    ∃ X D, Blocks c S (3*t) X D := by
  obtain ⟨X,D,xv,dc,hit⟩ := fan_transversals bad
  refine ⟨X,D,fun v => (xv v).trans (by omega),fun v => (dc v).trans (by omega),?_⟩
  intro v hv u hu y hy vu vy uy a b e
  exact hit v hv (u,y) ⟨hu,hy,vu,vy,uy,a,b,e⟩

theorem fan_ring (sym : ∀ x y, c x y = c y x) (ht : 1 ≤ t)
    (h : Fan c S t) : RingIn c S ∅ 3 := by
  classical
  obtain ⟨v,hv,f,b,_⟩ := h
  let p := f ⟨0,ht⟩
  have w : Blade c S v p := b _
  have a := (Trail.start c ∅ hv).step w.left
    (by simp [verts,w.vl.symm]) (by simp) (by simp [links])
  have d := a.step w.right
    (by rw [verts_snoc]; simp [verts,w.vr.symm,w.lr.symm]) (by simp)
    (by simp [links_snoc,links,w.first.symm])
  apply d.close (by simp)
  rw [links_snoc, links_snoc]
  simp [links,sym p.2 v,w.spokes.symm,w.second]

end ShortChain

end


/- ShortRoot.lean -/
section
/-! Prescribing the first vertex and protecting both vertices and colours. -/
open Finset
namespace ShortChain
variable {V C : Type*}

def RootCycle (c : V → V → C) (S : Finset V) (F : Finset C) (v : V) (l : ℕ) : Prop :=
  ∃ f : ℕ → V, f 0 = v ∧ f l = f 0 ∧ Set.InjOn f ↑(range l) ∧
    Set.InjOn (fun i => c (f i) (f (i+1))) ↑(range l) ∧
    ∀ i < l, f i ∈ S ∧ c (f i) (f (i+1)) ∉ F

def RootSupply [DecidableEq V] (c : V → V → C) (S : Finset V) (v : V) (h : ℕ) : Prop :=
  ∀ (U : Finset V) (F : Finset C), U.card ≤ h → F.card ≤ h → v ∉ U →
    ∀ l : ℕ, 3 ≤ l → l ≤ h → RootCycle c (S \ U) F v l

def Blocked [DecidableEq V] [DecidableEq C] (c : V → V → C) (S : Finset V) (v : V)
    (D : Finset C) (h : ℕ) : Prop :=
  ∃ U : Finset V, U.card ≤ h ∧ v ∉ U ∧ U.image (c v) ⊆ D ∧
    ∃ l : ℕ, 3 ≤ l ∧ l ≤ h ∧ ¬ RootCycle c (S \ U) D v l

end ShortChain

end


/- ShortFork.lean -/
section
/-! Two triangles and an available end. A forbidden fork implies rigidity
on each edge between available ends. -/
namespace ShortChain.ChainRate
open Finset
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {c : V → V → C} {S T : Finset V} {B : Finset C} {v w y z : V} {h b A : ℕ}

/-- w is the end where more cycles may be attached. -/
def Fork (c : V → V → C) (S : Finset V) (h : ℕ) : Prop :=
  ∃ w ∈ S, RootSupply c S w h ∧ ∃ y z, Blade c S w (y,z) ∧
    RootCycle c (S \ {w,z}) {c w y,c w z,c y z} y 3

lemma three_colours (a b d : C) : ({a,b,d} : Finset C).card ≤ 3 :=
  (card_insert_le _ _).trans (by have := card_insert_le b ({d} : Finset C); rw [card_singleton] at this; omega)

lemma rigid (hh : 3 ≤ h) (bad : ¬ Fork c S h)
    (hw : w ∈ S) (rw : RootSupply c S w h) (ry : RootSupply c S y h)
    (hy : y ∈ S) (hz : z ∈ S) (wy : w ≠ y) (wz : w ≠ z) (yz : y ≠ z)
    (d : c w y ≠ c w z) (e : c w y ≠ c y z) : c w z = c y z := by
  by_contra f
  have card : ({w,z} : Finset V).card ≤ h := (card_insert_le _ _).trans (by simp;omega)
  exact bad ⟨w,hw,rw,y,z,⟨hy,hz,wy,wz,yz,d,e,f⟩,
    ry _ _ card ((three_colours ..).trans hh) (by simp [wy.symm,yz]) _ le_rfl hh⟩

lemma rim {F : Finset C} (sym : ∀ x y, c x y = c y x)
    (hv : v ∈ T) (hy : y ∈ T) (hz : z ∈ T) (yv : y ≠ v) (yz : y ≠ z) (vz : v ≠ z)
    (a : c v y ∉ F) (d : c v z ∉ insert (c v y) F)
    (e : c y z ∉ insert (c v y) F) (diff : c y z ≠ c v z) :
    RootCycle c T F y 3 := by
  simp only [mem_insert,not_or] at d e
  obtain ⟨f,p,f0,f2,cols,_⟩ := seed hy hv yv (by rwa [sym] : c y v ∉ F) hz yz vz d.2
    (by rw [sym y v]; exact d.1)
  have ca : c (f 2) (f 0) ∉ F := by rw [f0,f2,sym z y];exact e.2
  have ne : c (f 2) (f 0) ∉ links c f 2 := by
    rw [f0,f2,sym z y,cols,sym y v,mem_insert,mem_singleton]
    exact fun j => j.elim diff e.1
  refine ⟨snoc f 2 (f 0),(snoc_old _ _ (Nat.zero_le 2)).trans f0,
    by rw [snoc_last,snoc_old _ _ (Nat.zero_le 2)],?_,p.diff_snoc ne,?_⟩
  · intro i hi j hj eq
    simp only [mem_coe,mem_range] at hi hj
    rw [snoc_old _ _ (by omega : i ≤ 2),snoc_old _ _ (by omega : j ≤ 2)] at eq
    exact p.inj (mem_range.mpr hi) (mem_range.mpr hj) eq
  · intro i hi
    rw [snoc_old _ _ (by omega : i ≤ 2)]
    refine ⟨p.sub _ (by omega),?_⟩
    rcases Nat.lt_or_eq_of_le (show i ≤ 2 by omega) with il | rfl
    · rw [snoc_old _ _ il]; exact p.ok i il
    · rw [snoc_last]; exact ca

/-- After choosing the page z of wy, finish the other triangle through vy. -/
lemma close_fork (sym : ∀ x y, c x y = c y x)
    (hw : w ∈ S) (rw : RootSupply c S w h) (hv : v ∈ S) (vw : v ≠ w) (vz : v ≠ z)
    (vy : v ≠ y) (p : Blade c S w (y,z)) (fin : FinishAt c (nbr c S B v) v 4 y)
    (d : c v y ≠ c w y) (e : c v y ≠ c w z) (f : c v y ≠ c y z) :
    Fork c S h := by
  let F : Finset C := {c w y,c w z,c y z}
  have a : c v y ∉ F := by simp [F,d,e,f]
  have u : ({w,y,z} : Finset V).card ≤ 4 := (three_colours ..).trans (by decide)
  have r : (insert (c v y) F).card ≤ 4 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right (three_colours ..) 1)
  obtain ⟨x,hx,free,cx,dx,diff⟩ := fin _ _ u r
  obtain ⟨xs,vx,_⟩ := mem_nbr.mp hx
  simp only [mem_insert,mem_singleton,not_or] at free
  refine ⟨w,hw,rw,y,z,p,rim sym (mem_sdiff.mpr ⟨hv,by simp [vw,vz]⟩)
    (mem_sdiff.mpr ⟨p.left,by simp [p.vl.symm,p.lr]⟩)
    (mem_sdiff.mpr ⟨xs,by simp [free]⟩) vy.symm (Ne.symm free.2.1) vx a dx cx diff⟩

end ShortChain.ChainRate

end


/- ShortCollision.lean -/
section
open Finset
namespace ShortChain.ChainRate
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

end ShortChain.ChainRate

end


/- ShortGuard.lean -/
section
/-!
# A colour-only transversal for butterflies

Sharing an outer vertex already forces a shared spoke colour.
The initial triangle contributes three colours. For each of them
that is avoidable, add all colours of a triangle avoiding it.
-/

namespace ShortChain
open Finset

variable {V C : Type*} {c : V → V → C} {S : Finset V} {v : V}

/-- E lists the colours common to every rainbow triangle at a centre.
D also includes witnesses to avoid each non-common spoke colour. -/
structure Guard (c : V → V → C) (S : Finset V) (D E : V → Finset C) : Prop where
  size : ∀ v, (D v).card ≤ 12
  sub : ∀ v, E v ⊆ D v
  cover : ∀ v ∈ S, ∀ u ∈ S, ∀ y ∈ S, Blade c S v (u,y) →
    c v u ∈ D v ∨ c v y ∈ D v ∨ c u y ∈ D v
  avoid : ∀ v ∈ S, ∀ u ∈ S, ∀ y ∈ S, Blade c S v (u,y) → c v u ∉ E v →
    c v y ∈ D v ∨ c u y ∈ D v
  common : ∀ v ∈ S, ∀ u ∈ S, ∀ y ∈ S, Blade c S v (u,y) →
    ∀ d ∈ E v, d = c v u ∨ d = c v y ∨ d = c u y

private noncomputable def ink (c : V → V → C) (v : V) (p : V × V) : Finset C := by
  classical
  exact {c v p.1, c v p.2, c p.1 p.2}

private theorem ink_three {p : V × V} (h : Blade c S v p) :
    (ink c v p).card = 3 := by
  classical
  simp [ink,h.spokes,h.first,h.second]

private theorem ink_hit {p r : V × V} (bad : ¬ FanAt c S v 2)
    (hp : Blade c S v p) (hr : Blade c S v r) :
    ∃ d ∈ ink c v p, d ∈ ink c v r := by
  classical
  obtain ⟨z,a,b⟩ := butterfly_iff.mp bad p hp r hr
  cases z with
  | inl x =>
    simp [marks] at a b
    refine ⟨c v x,?_,?_⟩
    · rcases a with rfl | rfl <;> simp [ink]
    · rcases b with rfl | rfl <;> simp [ink]
  | inr d => exact ⟨d,by simpa [marks,ink] using a,by simpa [marks,ink] using b⟩

private theorem guard_at (bad : ¬ Fan c S 2) (v : V) :
    ∃ D E : Finset C, D.card ≤ 12 ∧ E ⊆ D ∧
      ∀ _ : v ∈ S, ∀ p, Blade c S v p →
        (∃ d ∈ ink c v p, d ∈ D) ∧
        (∀ i ∉ E, ∃ d ∈ ink c v p, d ∈ D ∧ d ≠ i) ∧
        E ⊆ ink c v p := by
  classical
  by_cases ex : v ∈ S ∧ ∃ a, Blade c S v a
  · obtain ⟨hv,a,ha⟩ := ex
    have nope : ¬ FanAt c S v 2 := fun h => bad ⟨v,hv,h⟩
    let A := ink c v a
    let E := A.filter fun d => ∀ p, Blade c S v p → d ∈ ink c v p
    have choices (i : C) : ∃ p, Blade c S v p ∧ (i ∉ E → i ∉ ink c v p) := by
      by_cases hi : i ∈ E
      · exact ⟨a,ha,fun hn => (hn hi).elim⟩
      by_cases h : i ∈ A
      · have e : ¬ ∀ p, Blade c S v p → i ∈ ink c v p :=
          fun hit => hi (mem_filter.mpr ⟨h,hit⟩)
        push_neg at e
        obtain ⟨p,hp,no⟩ := e
        exact ⟨p,hp,fun _ => no⟩
      exact ⟨a,ha,fun _ => h⟩
    choose f hf using choices
    let R := fun i => ink c v (f i)
    let D := A ∪ A.biUnion R
    have ad : A ⊆ D := subset_union_left
    refine ⟨D,E,?_,(filter_subset _ _).trans ad,?_⟩
    · have ax : A.card = 3 := ink_three ha
      have h := card_biUnion_le_card_mul A R 3
        (fun i _ => (ink_three (hf i).1).le)
      apply (card_union_le _ _).trans
      omega
    intro _ p hp
    obtain ⟨j,hj,ja⟩ := ink_hit nope hp ha
    refine ⟨⟨j,hj,ad ja⟩,?_,fun i hi => (mem_filter.mp hi).2 p hp⟩
    intro i ni
    by_cases hi : i ∈ A
    · obtain ⟨d,hd,df⟩ := ink_hit nope hp (hf i).1
      refine ⟨d,hd,mem_union_right _ (mem_biUnion.mpr ⟨i,hi,df⟩),?_⟩
      exact fun eq => (hf i).2 ni (eq ▸ df)
    exact ⟨j,hj,ad ja,fun eq => hi (eq ▸ ja)⟩
  exact ⟨∅,∅,by simp,Subset.rfl,fun hv p hp => (ex ⟨hv,p,hp⟩).elim⟩

theorem guards (sym : ∀ x y, c x y = c y x) (bad : ¬ Fan c S 2) :
    ∃ D E, Guard c S D E := by
  classical
  choose D E h using guard_at bad
  refine ⟨D,E,fun v => (h v).1,fun v => (h v).2.1,?_,?_,?_⟩
  · intro v hv u _ y _ b
    obtain ⟨d,hd,hD⟩ := ((h v).2.2 hv (u,y) b).1
    simp [ink] at hd
    rcases hd with rfl | rfl | rfl <;> simp [hD]
  · intro v hv u _ y _ b ni
    have reverse : Blade c S v (y,u) :=
      ⟨b.right,b.left,b.vr,b.vl,b.lr.symm,b.spokes.symm,
        by simpa only [sym y u] using b.second,by simpa only [sym y u] using b.first⟩
    obtain ⟨d,hd,hD,ne⟩ := ((h v).2.2 hv (y,u) reverse).2.1 _ ni
    simp [ink,sym y u,ne] at hd
    rcases hd with rfl | rfl <;> simp [hD]
  · intro v hv u _ y _ b i hi
    simpa [ink] using ((h v).2.2 hv (u,y) b).2.2 hi

end ShortChain

end
