import Rainbow.Double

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
