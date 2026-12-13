import Rainbow.Paths106

/-! Pinned terminals. No acyclicity assumption enters this step. -/
open Finset
namespace Rainbow.Crossing
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
    {S : Finset V} {c : V → V → C} {h q m : ℕ}
    {G : ℕ → ℕ → Prop} {D X : Finset ℕ} {f : ℕ → V}

set_option maxHeartbeats 800000 in
theorem route (sym : ∀ u v, c u v = c v u)
    (start : Maps c S G D f)
    (can : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → Channel c S m h (f i) (f j))
    (plan : Plan D G m X) (small : X.card ≤ q) (space : q*q+q ≤ h) :
    ∃ g, Maps c S G X g ∧ ∀ i ∈ D, g i = f i := by
  induction plan with
  | start => exact ⟨_,start,fun _ _ => rfl⟩
  | @add X p l long prev seg ih =>
    have sub := prev.sub
    have size := (card_le_card (show X ⊆ X ∪ verts p l from subset_union_left)).trans small
    obtain ⟨g,base,agree⟩ := ih size
    let U := ((X.image g).erase (g (p 0))).erase (g (p l))
    let F := (X ×ˢ X).image fun e => c (g e.1) (g e.2)
    have ub : U.card ≤ h :=
      card_erase_le.trans (card_erase_le.trans (card_image_le.trans (size.trans (by omega))))
    have fb : F.card ≤ h := card_image_le.trans
      ((card_product _ _).le.trans ((Nat.mul_le_mul size size).trans (by omega)))
    have pos := seg.long
    have le := seg.bound small
    have ne : p 0 ≠ p l := fun eq => (show 0 ≠ l by omega)
      (seg.simple (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) eq)
    have use := can _ seg.left _ seg.right ne
    rw [← agree _ seg.left,← agree _ seg.right] at use
    obtain ⟨t,trail,a,b⟩ := use U F ub fb (by simp [U]) (by simp [U]) l long (by omega)
    have ban (i) (hi : i ∈ X) (out : g i ∉ U) :
        g i = g (p 0) ∨ g i = g (p l) := by
      by_contra! no
      exact out (mem_erase.mpr ⟨no.2,mem_erase.mpr ⟨no.1,mem_image_of_mem _ hi⟩⟩)
    have ink (i) (hi : i ∈ X) (j) (hj : j ∈ X) : c (g i) (g j) ∈ F :=
      mem_image.mpr ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,rfl⟩
    obtain ⟨u,fit,same⟩ := splice sym sub seg base trail a b ban ink
    exact ⟨u,fit,fun i hi => (same i (sub hi)).trans (agree i hi)⟩

end Rainbow.Crossing
