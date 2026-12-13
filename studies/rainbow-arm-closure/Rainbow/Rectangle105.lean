import Rainbow.Counts

open Finset
namespace Rainbow.Stem
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
    {c : V → V → C} {S H Y : Finset V} {b A : ℕ}

/-- Both orientations of a cross edge are counted. -/
lemma rectangle (cap : Caps c S ∅ b A) (hs : H ⊆ S) (ys : Y ⊆ S)
    (sep : Disjoint H Y) (big : A < H.card*Y.card) (j : C) :
    ∃ x ∈ H, ∃ y ∈ Y, c x y ≠ j := by
  by_contra! mono
  have hit : (H ×ˢ Y) ∪ (Y ×ˢ H) ⊆ pairs c S {j} := by
    rintro ⟨x,y⟩ m
    simp only [mem_union,mem_product] at m
    rcases m with ⟨h,g⟩|⟨g,h⟩
    · exact mem_pairs.mpr ⟨hs h,ys g,fun e => disjoint_left.mp sep h (e.symm ▸ g),
        mem_singleton.mpr (mono _ h _ g)⟩
    exact mem_pairs.mpr ⟨ys g,hs h,fun e => disjoint_left.mp sep h (e ▸ g),
      mem_singleton.mpr ((cap.sym ..).trans (mono _ h _ g))⟩
  have dis : Disjoint (H ×ˢ Y) (Y ×ˢ H) :=
    disjoint_left.mpr fun _ h g => disjoint_left.mp sep (mem_product.mp h).1 (mem_product.mp g).1
  have le := (card_le_card hit).trans (cap.all j)
  rw [card_union_of_disjoint dis,card_product,card_product,mul_comm Y.card] at le
  omega

/-- A fixed colour cap forbids a monochromatic rectangle. The first
two vertices lie on its short side and the third on the other side. -/
theorem turn (cap : Caps c S ∅ b A) (hs : H ⊆ S) (ys : Y ⊆ S)
    (sep : Disjoint H Y) (two : 1 < H.card) (big : A < H.card*Y.card) :
    ∃ a ∈ H, ∃ b ∈ H, ∃ z ∈ Y, a ≠ b ∧ c a b ≠ c b z := by
  obtain ⟨u,hu,v,hv,ne⟩ := one_lt_card.mp two
  obtain ⟨x,hx,y,hy,diff⟩ := rectangle cap hs ys sep big (c v u)
  by_contra! no
  apply diff
  by_cases e : x=u
  · subst x
    exact (no _ hv _ hu _ hy ne.symm).symm
  exact (no _ hu _ hx _ hy (Ne.symm e)).symm.trans
    ((cap.sym ..).trans ((no _ hx _ hu _ hy e).trans (no _ hv _ hu _ hy ne.symm).symm))

/-- Overlap is allowed before choosing the short side. -/
theorem crossing {m n : ℕ} (cap : Caps c S ∅ b A) (hs : H ⊆ S) (ys : Y ⊆ S)
    (hi : m ≤ H.card) (lo : m+n ≤ Y.card) (two : 1 < m) (big : A < m*n) :
    ∃ a ∈ H, ∃ b ∈ H, ∃ z ∈ Y, a ≠ b ∧ a ≠ z ∧ b ≠ z ∧ c a b ≠ c b z := by
  obtain ⟨D,sub,card⟩ := exists_subset_card_eq hi
  have inc : Y ⊆ D ∪ (Y \ D) := by
    intro y h
    by_cases t : y ∈ D
    · exact mem_union_left _ t
    exact mem_union_right _ (mem_sdiff.mpr ⟨h,t⟩)
  have many : n ≤ (Y \ D).card := by
    have := (card_le_card inc).trans (card_union_le ..)
    omega
  obtain ⟨a,ha,b,hb,z,hz,e,g⟩ := turn cap (sub.trans hs) (sdiff_subset.trans ys)
    disjoint_sdiff (by omega) (big.trans_le (Nat.mul_le_mul card.ge many))
  obtain ⟨h,out⟩ := mem_sdiff.mp hz
  exact ⟨a,sub ha,b,sub hb,z,h,e,fun k => out (k ▸ ha),fun k => out (k ▸ hb),g⟩

end Rainbow.Stem
