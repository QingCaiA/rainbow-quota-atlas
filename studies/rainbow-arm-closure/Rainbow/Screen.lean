import Rainbow.Incidence
import Rainbow.Double

/-!
Charge the targets of a centre against an arbitrary subset of its
monochromatic neighbours. Frequencies for the charging palette are
computed on the leaves themselves. The triangle argument adapts
Rainbow/FanStep.lean of QingCaiA/rainbow-windmill-budgets.
-/

open Finset
namespace Rainbow.Layer

variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S R Z : Finset V} {B : Finset C} {b A q : ℕ}
  {c : V → V → C} {D : V → Finset C} {w u : V} {r : C}

noncomputable def screenRate (q : ℕ) : ℕ := 4*(10*q*q+1)

private lemma screen_leaves (H : Caps c S B b A) (G : Lists c S q D b)
    (hq : 12 ≤ q) (hw : w ∈ S) (star : R ⊆ nbr c S {r} w)
    (clear : ∀ y ∈ R, r ∉ D y) (big : 100*q^2*b ≤ R.card)
    (hu : u ∈ targets c S B D w)
    (clean : 100*q^2*(mentions D S (c w u)).card ≤ b) (exclude : r ∉ D u) :
    R.card ≤ 2*(nbr c S (insert r (Petals.frequent D R (10*q))) u).card := by
  let F := Petals.frequent D R (10*q)
  let W := (D u \ F).biUnion (mentions D R)
  let P := insert r F
  obtain ⟨hwu,du⟩ := mem_filter.mp hu
  obtain ⟨us,wu,d⟩ := mem_nbr.mp hwu
  have bp := H.pos
  have q2 : 1 ≤ 100*q^2 := by nlinarith
  have rb : b < R.card := by
    refine lt_of_lt_of_le ?_ big
    simpa using Nat.mul_lt_mul_of_pos_right (show 1 < 100*q^2 by nlinarith) bp
  have hr : r ∉ B := fun h =>
    (not_lt_of_ge ((card_le_card star).trans (degree_bound H.sym hw (H.small _ h)))) rb
  have dr : c w u ≠ r := fun e => hr (e ▸ d)
  let J := (nbr c S {r} w).filter fun y => w ∈ fault c S D y
  let K := fault c S D u ∪ J
  have ex : K.card ≤ 2*q*b := by
    have d := G.thin u us
    have j : J.card ≤ q*b := G.radial w hw r
    apply (card_union_le _ _).trans
    linarith
  have sub : R \ K ⊆ mentions D S (c w u) ∪ nbr c S B u ∪ W ∪ nbr c S P u := by
    intro y edge
    obtain ⟨hy,miss⟩ := mem_sdiff.mp edge
    have eu : y ∉ fault c S D u := fun a => miss (mem_union_left _ a)
    have ey : w ∉ fault c S D y := fun a =>
      miss (mem_union_right _ (mem_filter.mpr ⟨star hy,a⟩))
    obtain ⟨ys,wy,re⟩ := mem_nbr.mp (star hy)
    have red := mem_singleton.mp re
    have uy : u ≠ y := fun e => dr ((congrArg (c w) e).trans red)
    by_cases nd : c w u ∈ D y
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨ys,nd⟩)))
    by_cases sm : c u y ∈ B
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_nbr.mpr ⟨ys,uy,sm⟩)))
    by_cases h : c u y ∈ P
    · exact mem_union_right _ (mem_nbr.mpr ⟨ys,uy,h⟩)
    have f : c u y ≠ r := fun e => h (mem_insert.mpr (.inl e))
    have g : c u y ≠ c w u := fun e => sm (e.symm ▸ d)
    have by' : Blade c S y (w,u) :=
      ⟨hw,us,wy.symm,uy.symm,wu,by simpa only [H.sym y w,H.sym y u,red] using f.symm,
        by simpa only [H.sym y w,red] using dr.symm,by simpa only [H.sym y u] using g⟩
    have iy := G.cover y ys w hw u us by'
    rw [H.sym y w,H.sym y u,red] at iy
    have bu : Blade c S u (w,y) :=
      ⟨hw,ys,wu.symm,uy,wy,by simpa only [H.sym u w] using g.symm,
        by simpa only [H.sym u w,red] using dr,by simpa only [red] using f⟩
    have iu := G.cover u us w hw y ys bu
    rw [H.sym u w,red] at iu
    exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
      ⟨c u y,mem_sdiff.mpr ⟨(iu.resolve_left du).resolve_right (fun p => p.elim exclude (fun e => eu e.2)),
        fun i => h (mem_insert_of_mem i)⟩,
        mem_filter.mpr ⟨hy,(iy.resolve_left (clear y hy)).resolve_right (fun p => p.elim nd (fun e => ey e.1))⟩⟩))
  have a := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right
    ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _))
  have hW : 10*W.card ≤ R.card := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < q by omega)
    rw [← mul_assoc, mul_comm q 10]
    exact Petals.rare_union G R u
  have hd := (Nat.le_mul_of_pos_left _ q2).trans clean
  have small := listed_row H G hq us
  have hq' : (10 + 40*q)*b ≤ R.card :=
    le_trans (Nat.mul_le_mul_right _ (by nlinarith)) big
  change R.card ≤ 2*(nbr c S P u).card
  have loss : R.card ≤ (R \ K).card + K.card := card_le_card_sdiff_add_card
  linarith only [a,hW,hd,small,hq',loss,ex]

/-- A star with a colour unlisted at every leaf bounds the number of
targets which do not list that colour, even outside the leaf set. -/
theorem screen (H : Caps c S B b A) (G : Lists c S q D b)
    (hq : 12 ≤ q) (hw : w ∈ S) (star : R ⊆ nbr c S {r} w)
    (clear : ∀ y ∈ R, r ∉ D y) (big : 100*q^2*b ≤ R.card)
    (hz : Z ⊆ targets c S B D w)
    (clean : ∀ u ∈ Z, 100*q^2*(mentions D S (c w u)).card ≤ b)
    (exclude : ∀ u ∈ Z, r ∉ D u) :
    R.card * Z.card ≤ screenRate q * A := by
  let P := insert r (Petals.frequent D R (10*q))
  have bp := H.pos
  have rp : 0 < R.card := lt_of_lt_of_le (by positivity) big
  have cp : P.card ≤ 10*q*q+1 := (card_insert_le ..).trans
    (Nat.add_le_add_right (Petals.frequent_card G R rp) 1)
  have zs : Z ⊆ S := hz.trans ((filter_subset _ _).trans (filter_subset _ _))
  calc
    _ = ∑ _u ∈ Z, R.card := by simp [mul_comm]
    _ ≤ ∑ u ∈ Z, 2*(nbr c S P u).card := sum_le_sum fun u h =>
      screen_leaves H G hq hw star clear big (hz h) (clean u h) (exclude u h)
    _ ≤ 2*mass c S P := by
      rw [← mul_sum]
      exact Nat.mul_le_mul_left _ (row_sum_le Subset.rfl zs c P)
    _ ≤ 2*((10*q*q+1)*(2*A)) := Nat.mul_le_mul_left _
      ((mass_bound _ _ _ _ (fun i _ => H.all i)).trans (Nat.mul_le_mul_right _ cp))
    _ = screenRate q * A := by unfold screenRate; ring

end Rainbow.Layer
