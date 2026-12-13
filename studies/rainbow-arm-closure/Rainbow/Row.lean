import Rainbow.Medium
import Rainbow.Loads
import Rainbow.Energy

/-! Compare an arbitrary vertex with a whole band of sources. -/
open Finset
namespace Rainbow.Layer
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T X Y : Finset V} {B : Finset C} {b A q L : ℕ}
  {c : V → V → C} {D : V → Finset C} {v u w : V} {U : V → Finset V}
  {z : V → ℕ}

noncomputable def rowRate (q : ℕ) := 2*q + 2*(100*q)^2 + (13*q+17)*(2*q)

namespace Links
variable (F : Links c S B D b A q U z)
include F

private lemma pool (hw : w ∈ S) (hL : b ≤ L) (P : V → Finset V)
    (sp : ∀ u, w ∈ spill c S D b u → w ∈ P u)
    (see : ∀ u, w ∈ W c S D u \ nbr c S B u → height c S D w ≤ 2*L ∨ w ∈ P u) :
    ∃ R : Finset V, R.card ≤ (13*q+17)*L ∧ ∀ u ∈ S, u ∉ R → w ∉ P u →
      w ≠ u ∧ c w u ∉ B ∧ c w u ∉ D w ∧ u ∉ fault c S D w ∧ L*(nbr c S {c w u} w).card ≤ A := by
  let part (i : C) := if (nbr c S {i} w).card ≤ b then nbr c S {i} w
    else if height c S D w ≤ 2*L then leaves c S D w i else ∅
  let Y := (D w).biUnion part
  have yl : Y.card ≤ q*(2*L) := by
    apply le_trans _ (Nat.mul_le_mul_right _ (F.lists.size w))
    apply card_biUnion_le_card_mul
    intro i _
    dsimp [part]
    split_ifs with a g
    · omega
    · exact (leaves_le ..).trans g
    · simp
  -- Include the exceptional vertices at w so that the remaining targets
  -- force the list condition, even if the source is itself exceptional.
  let T := insert w (nbr c S B w ∪ slice c S D A L w ∪ Y)
  refine ⟨T ∪ fault c S D w,?_,?_⟩
  · apply (card_union_le _ _).trans
    have l := (card_insert_le w (nbr c S B w ∪ slice c S D A L w ∪ Y)).trans
      (Nat.add_le_add_right ((card_union_le _ _).trans
        (Nat.add_le_add_right (card_union_le _ _) _)) _)
    have lp := F.caps.pos.trans hL
    have thin : (fault c S D w).card ≤ q*b := by have := F.lists.thin w hw; omega
    unfold T
    linarith only [l,yl,thin,listed_row F.caps F.lists F.large hw,
      slice_card F.caps F.lists hL hw (F.lim w hw),lp,Nat.mul_le_mul_left (3*q) hL]
  intro u hu h np
  have clean : u ∉ fault c S D w := fun p => h (mem_union_right _ p)
  have no : u ∉ T := fun p => h (mem_union_left _ p)
  simp only [T,mem_insert,mem_union,not_or] at no
  have ne := Ne.symm no.1
  have nb : c w u ∉ B := fun a => no.2.1.1 (mem_nbr.mpr ⟨hu,ne,a⟩)
  have nd : c w u ∉ D w := by
    intro h
    apply no.2.2
    apply mem_biUnion.mpr
    refine ⟨_,h,?_⟩
    have a : u ∈ nbr c S {c w u} w := mem_nbr.mpr ⟨hu,ne,mem_singleton_self _⟩
    unfold part
    split_ifs with sm lt
    · exact a
    · exact mem_filter.mpr ⟨a,fun j => np (sp u (mem_filter.mpr ⟨hw,ne,j,lt_of_not_ge sm⟩))⟩
    · have j : c w u ∉ D u := fun i => np (sp u (mem_filter.mpr ⟨hw,ne,i,lt_of_not_ge sm⟩))
      apply False.elim
      apply lt
      apply Or.resolve_right _ np
      exact see u (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hw,ne,h,j⟩,
        fun p => nb ((F.caps.sym u w) ▸ (mem_nbr.mp p).2.2)⟩)
  exact ⟨ne,nb,nd,clean,le_of_not_gt (fun a => no.2.1.2 (mem_filter.mpr ⟨hu,ne,nd,a⟩))⟩

private lemma single (hw : w ∈ S) (hv : v ∈ S) (ne : w ≠ v)
    (nr : c w v ∉ D w ∪ B) (R E : Finset V)
    (clear : ∀ u ∈ S, u ∉ R → u ∉ E →
      w ≠ u ∧ c w u ∉ B ∧ c w u ∉ D w ∧ u ∉ fault c S D w ∧ L*(nbr c S {c w u} w).card ≤ A) :
    L*z v ≤ L*(nbr c S (B ∩ D w) v).card +
      L*(U v ∩ R).card + L*(U v ∩ E).card + A := by
  let M := (U v \ (R ∪ E)) \ nbr c S (B ∩ D w) v
  have bound : L*M.card ≤ A := by
    have eq (u) (h : u ∈ M) : u ∈ nbr c S {c w v} w ∧ L*(nbr c S {c w v} w).card ≤ A := by
      obtain ⟨a,d⟩ := mem_sdiff.mp h
      obtain ⟨uv,miss⟩ := mem_sdiff.mp a
      obtain ⟨us,vu,small⟩ := mem_nbr.mp (mem_filter.mp (F.edge v hv uv)).1
      obtain ⟨wu,nb,nd,clean,cost⟩ := clear u us (fun t => miss (mem_union_left _ t))
        (fun t => miss (mem_union_right _ t))
      have n : c v u ∉ D w := fun p => d (mem_nbr.mpr ⟨us,vu,mem_inter.mpr ⟨small,p⟩⟩)
      have e : c w v = c w u := by
        by_contra diff
        have hit := F.lists.cover w hw v hv u us
          ⟨hv,us,ne,wu,vu,diff,fun j => nr (mem_union_right _ (j.symm ▸ small)),
            fun j => nb (j.symm ▸ small)⟩
        have rest := (hit.resolve_left (fun a => nr (mem_union_left _ a))).resolve_left nd
        exact clean ((rest.resolve_left n).2)
      rw [e]
      exact ⟨mem_nbr.mpr ⟨us,wu,mem_singleton_self _⟩,cost⟩
    rcases M.eq_empty_or_nonempty with a | ⟨u,h⟩
    · simp [a]
    exact (Nat.mul_le_mul_left _ (card_le_card fun x hx => (eq x hx).1)).trans (eq u h).2
  have sub : U v ⊆ nbr c S (B ∩ D w) v ∪ (U v ∩ R) ∪ (U v ∩ E) ∪ M := by
    intro u hu
    simp only [M,mem_union,mem_inter,mem_sdiff]
    tauto
  have h := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right
    ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _))
  rw [F.weight]
  linarith only [bound,Nat.mul_le_mul_left L h]

theorem band_row (hw : w ∈ S) (hL : b ≤ L) (hx : X ⊆ S)
    (rank : ∀ v ∈ X, L ≤ height c S D v ∧ height c S D v < 2*L)
    (P : V → Finset V) (sp : ∀ u, w ∈ spill c S D b u → w ∈ P u)
    (see : ∀ u, w ∈ W c S D u \ nbr c S B u → height c S D w ≤ 2*L ∨ w ∈ P u) :
    (∑ v ∈ X.filter (fun v => w ≠ v ∧ c w v ∉ D w ∪ B), z v) ≤
      rowRate q*A + charge S X U P w := by
  obtain ⟨R,rs,clear⟩ := F.pool hw hL P sp see
  let E := S.filter fun u => w ∈ P u
  let Y := X.filter (fun v => w ≠ v ∧ c w v ∉ D w ∪ B)
  have sub : Y ⊆ X := filter_subset _ _
  have pos : 0 < L := F.caps.pos.trans hL
  have yl : Y.card ≤ (100*q)^2*(2*L) := low_card F.caps F.lists F.large (sub.trans hx)
    (by omega) (fun v hv => (rank v (sub hv)).2.le)
  have sum := sum_le_sum (s := Y) (fun v hv => F.single hw (hx (sub hv))
    (mem_filter.mp hv).2.1 (mem_filter.mp hv).2.2 R E (L := L)
    (fun u hu hr he => clear u hu hr (fun a => he (mem_filter.mpr ⟨hu,a⟩))))
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,← mul_sum,
    sum_const,smul_eq_mul] at sum
  have small : (∑ v ∈ Y, (nbr c S (B ∩ D w) v).card) ≤ q*(2*A) :=
    (row_sum_le Subset.rfl (sub.trans hx) c _).trans
      ((mass_bound _ _ _ _ (fun i _ => F.caps.all i)).trans
      (Nat.mul_le_mul_right _ ((card_le_card inter_subset_right).trans (F.lists.size w))))
  have exc : (∑ v ∈ Y, (U v ∩ E).card) ≤ charge S X U P w := by
    apply (sum_le_sum_of_subset sub).trans
    rw [load_flip]
    simp only [E,charge,sum_filter,le_refl]
  have cost : L*(∑ v ∈ Y, (U v ∩ R).card) ≤ (13*q+17)*L*(2*q*A) := by
    rw [load_flip,mul_comm,sum_mul]
    apply le_trans _ (Nat.mul_le_mul_right (2*q*A) rs)
    simpa only [sum_const,smul_eq_mul] using sum_le_sum (s := R)
      (fun u _ => F.cap (sub.trans hx) pos (fun v hv _ => (rank v (sub hv)).1) u)
  apply Nat.le_of_mul_le_mul_left _ pos
  unfold rowRate
  change L * (∑ v ∈ Y, z v) ≤ _
  linarith only [sum,cost,Nat.mul_le_mul_left L small,Nat.mul_le_mul_left L exc,
    Nat.mul_le_mul_right A yl]

end Links
end Rainbow.Layer
