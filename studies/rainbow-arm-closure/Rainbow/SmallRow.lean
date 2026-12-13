import Rainbow.Guard
import Rainbow.Counts

/-!
# Degree in a collection of locally sparse colours

At a centre v discard spokes in its guard. Among the other spokes,
after dropping exceptional endpoints, two of distinct colours require a spoke
colour or a guard colour. Count both orientations of the joining edges.
-/

namespace Rainbow
open Finset
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S : Finset V} {B : Finset C} {c : V → V → C} {b A : ℕ}
  {D E : V → Finset C}

/-- Spokes occurring in triangles that escape the list of their centre. -/
noncomputable def fault (c : V → V → C) (S : Finset V) (D : V → Finset C) (v : V) := by
  classical
  exact S.filter fun w => ∃ x ∈ S, Blade c S v (w,x) ∧ c v w ∉ D v ∧
    c v x ∉ D v ∧ c w x ∉ D v

omit [DecidableEq V] in
theorem mem_fault {w v : V} :
    w ∈ fault c S D v ↔ w ∈ S ∧ ∃ x ∈ S, Blade c S v (w,x) ∧
      c v w ∉ D v ∧ c v x ∉ D v ∧ c w x ∉ D v := by
  classical
  simp only [fault,mem_filter]

/-- Two sparse exception sets, one at a root and one along a star. -/
structure Lists (c : V → V → C) (S : Finset V) (q : ℕ) (D : V → Finset C) (b : ℕ) : Prop where
  size : ∀ v, (D v).card ≤ q
  thin : ∀ v ∈ S, 4 * (fault c S D v).card ≤ q*b
  radial : ∀ w ∈ S, ∀ i, ((nbr c S {i} w).filter fun y => w ∈ fault c S D y).card ≤ q*b
  lim : ∀ w ∈ S, ∀ i ∉ D w, (nbr c S {i} w).card ≤ (4*q+8)*b
  cover : ∀ v ∈ S, ∀ u ∈ S, ∀ y ∈ S, Blade c S v (u,y) →
    c v u ∈ D v ∨ c v y ∈ D v ∨ c u y ∈ D v ∨ (u ∈ fault c S D v ∧ y ∈ fault c S D v)

lemma listed_spokes (H : Caps c S B b A) {q : ℕ} (G : Lists c S q D b) (hq : 12 ≤ q)
    {v : V} (hv : v ∈ S) {T : Finset V} (ht : T ⊆ S) {I : Finset C} {s : ℕ}
    (lim : ∀ x ∈ T, ∀ i ∈ I, (nbr c T {i} x).card ≤ s) (hvt : v ∈ T) (hs : b ≤ s) :
    (nbr c T I v).card ≤ 2*q*s := by
  let W := nbr c T (I \ D v) v \ fault c S D v
  let J := I ∩ D v
  have nt : nbr c T I v ⊆ (W ∪ fault c S D v) ∪ J.biUnion (fun i => nbr c T {i} v) := by
    intro x hx
    obtain ⟨a,e,d⟩ := mem_nbr.mp hx
    by_cases hd : c v x ∈ D v
    · exact mem_union_right _ (mem_biUnion.mpr
        ⟨_,mem_inter.mpr ⟨d,hd⟩,mem_nbr.mpr ⟨a,e,mem_singleton_self _⟩⟩)
    apply mem_union_left
    by_cases ex : x ∈ fault c S D v
    · exact mem_union_right _ ex
    exact mem_union_left _ (mem_sdiff.mpr ⟨mem_nbr.mpr ⟨a,e,mem_sdiff.mpr ⟨d,hd⟩⟩,ex⟩)
  have n0 : (nbr c T I v).card ≤ (W.card + (fault c S D v).card) + q*s := by
    apply (card_le_card nt).trans
    apply (card_union_le _ _).trans
    apply Nat.add_le_add (card_union_le _ _)
    apply (card_biUnion_le_card_mul J (fun i => nbr c T {i} v) s
      (fun i hi => lim v hvt _ (mem_inter.mp hi).1)).trans
    exact Nat.mul_le_mul_right _ ((card_le_card inter_subset_right).trans (G.size v))
  have wt : W ⊆ T := sdiff_subset.trans (filter_subset _ _)
  let Q := fun x => nbr c T {c v x} x
  let Y := fun x => W.filter (fun y => x ∈ Q y)
  have room (x) (hx : x ∈ W) :
      W.card ≤ s + s + (Y x).card + (nbr c W (D v) x).card := by
    obtain ⟨xt,vx,h⟩ := mem_nbr.mp (mem_sdiff.mp hx).1
    obtain ⟨xi,xd⟩ := mem_sdiff.mp h
    let P := nbr c T {c v x} v
    have cover : W ⊆ P ∪ Q x ∪ Y x ∪ nbr c W (D v) x := by
      intro y hy
      obtain ⟨yt,vy,d⟩ := mem_nbr.mp (mem_sdiff.mp hy).1
      by_cases same : c v x = c v y
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _
          (mem_nbr.mpr ⟨yt,vy,mem_singleton.mpr same.symm⟩)))
      have xy : x ≠ y := fun e => same (congrArg (c v) e)
      by_cases first : c v x = c x y
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _
          (mem_nbr.mpr ⟨yt,xy,mem_singleton.mpr first.symm⟩)))
      by_cases second : c v y = c x y
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr
          ⟨hy,mem_nbr.mpr ⟨xt,xy.symm,mem_singleton.mpr ((H.sym _ _).trans second.symm)⟩⟩))
      have hit := G.cover v hv x (ht xt) y (ht yt)
        ⟨ht xt,ht yt,vx,vy,xy,same,first,second⟩
      exact mem_union_right _ (mem_nbr.mpr
        ⟨hy,xy,((hit.resolve_left xd).resolve_left (mem_sdiff.mp d).2).resolve_right (fun p => (mem_sdiff.mp hx).2 p.1)⟩)
    apply (card_le_card cover).trans
    apply (card_union_le _ _).trans
    apply Nat.add_le_add_right
    apply (card_union_le _ _).trans
    apply Nat.add_le_add_right
    exact (card_union_le _ _).trans (Nat.add_le_add (lim v hvt _ xi) (lim x xt _ xi))
  have col : (∑ x ∈ W, (Y x).card) ≤ W.card*s := by
    have flip : (∑ x ∈ W, (Y x).card) =
        ∑ y ∈ W, (W.filter (fun x => x ∈ Q y)).card := by
      simp only [Y,card_eq_sum_ones,sum_filter]
      rw [sum_comm]
    rw [flip]
    apply le_trans _ (sum_const_nat (s := W) (f := fun _ => s) (fun _ _ => rfl)).le
    apply sum_le_sum
    intro y hy
    apply le_trans _ (lim y (wt hy) _ (mem_sdiff.mp (mem_nbr.mp (mem_sdiff.mp hy).1).2.2).1)
    exact card_le_card (fun x hx => (mem_filter.mp hx).2)
  have guard : mass c W (D v) ≤ 2*q*s^2 := by
    have h := H.sub (wt.trans ht) (show B ⊆ B from Subset.rfl)
    apply (mass_bound c W (D v) A (fun i _ => h.all i)).trans
    have ha : A ≤ s^2 := H.sq.trans (by gcongr)
    nlinarith only [Nat.mul_le_mul (G.size v) ha]
  have bound := sum_le_sum room
  rw [sum_add_distrib, sum_add_distrib, ← mass_rows] at bound
  simp only [sum_const, smul_eq_mul] at bound
  have w : 4*W.card ≤ 3*q*s := by
    by_contra! oversize
    nlinarith only [bound,col,guard,
      Nat.mul_lt_mul_of_pos_right oversize (by omega : 0 < W.card),
      Nat.mul_le_mul_right s oversize.le, Nat.mul_le_mul_right (s*W.card) hq,
      Nat.zero_le (s*W.card)]
  linarith only [n0,w,G.thin v hv,Nat.mul_le_mul_left q hs,Nat.zero_le (q*s)]

lemma listed_row (H : Caps c S B b A) {q : ℕ} (G : Lists c S q D b) (hq : 12 ≤ q)
    {v : V} (hv : v ∈ S) : (nbr c S B v).card ≤ 2*q*b :=
  listed_spokes H G hq hv Subset.rfl (fun _ hx _ hi =>
    degree_bound H.sym hx (H.small _ hi)) hv le_rfl

end Rainbow
