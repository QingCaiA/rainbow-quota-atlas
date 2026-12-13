import Rainbow.Rank
import Rainbow.Double

/-! Each target lists the colour of a largest star with unmarked leaves. -/
open Finset
namespace Rainbow.Layer
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T X Y : Finset V} {B : Finset C} {b A q L : ℕ}
  {c : V → V → C} {D : V → Finset C} {v u w : V} {U : V → Finset V}
  {z : V → ℕ}

structure Links (c : V → V → C) (S : Finset V) (B : Finset C)
    (D : V → Finset C) (b A q : ℕ) (U : V → Finset V) (z : V → ℕ) : Prop where
  caps : Caps c S B b A
  lists : Lists c S q D b
  large : 12 ≤ q
  order : b ≤ A
  lim : ∀ w ∈ S, ∀ i ∉ D w, (nbr c S {i} w).card ≤ (4*q+8)*b
  edge : ∀ v ∈ S, U v ⊆ targets c S B D v
  high : ∀ v ∈ S, height c S D v < 100*q^2*b → U v = ∅
  key : ∀ v ∈ S, 0 < height c S D v → ∃ r,
    (leaves c S D v r).card = height c S D v ∧ ∀ u ∈ U v, r ∈ D u
  weight : ∀ v, z v = (U v).card

noncomputable def load (X : Finset V) (U : V → Finset V) (u : V) :=
  (X.filter fun v => u ∈ U v).card

noncomputable def charge (S X : Finset V) (U P : V → Finset V) (w : V) :=
  ∑ u ∈ S, if w ∈ P u then load X U u else 0

lemma load_flip (X S : Finset V) (U : V → Finset V) :
    (∑ v ∈ X, ((U v) ∩ S).card) = ∑ u ∈ S, load X U u := by
  have e (v : V) : U v ∩ S = S.filter fun u => u ∈ U v := by
    ext; simp [and_comm]
  simp only [e,load,card_eq_sum_ones,sum_filter]
  rw [sum_comm]

lemma charge_flip (S X T : Finset V) (U P : V → Finset V) (z : V → ℕ) :
    (∑ w ∈ T, z w * charge S X U P w) =
      ∑ u ∈ S, load X U u * (∑ w ∈ T ∩ P u, z w) := by
  have e (u : V) : T ∩ P u = T.filter fun w => w ∈ P u := by ext; simp
  simp only [charge,e,sum_filter,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  simp only [mul_comm]

namespace Links
variable (F : Links c S B D b A q U z)
include F

lemma dest (hv : v ∈ S) : U v ⊆ S :=
  fun _ hu => (mem_nbr.mp (mem_filter.mp (F.edge v hv hu)).1).1

lemma size (hv : v ∈ S) : z v ≤ 2*q*b := by
  rw [F.weight]
  exact (card_le_card (F.edge _ hv)).trans ((card_filter_le _ _).trans
    (listed_row F.caps F.lists F.large hv))

lemma total (hx : X ⊆ S) : (∑ u ∈ S, load X U u) = ∑ v ∈ X, z v := by
  rw [← load_flip]
  apply sum_congr rfl
  intro v hv
  rw [inter_eq_left.mpr (F.dest (hx hv)),F.weight]

lemma cap (hx : X ⊆ S) (hl : 0 < L)
    (h : ∀ v ∈ X, U v ≠ ∅ → L ≤ height c S D v) (u : V) :
    load X U u * L ≤ 2*q*A := by
  let Y := X.filter fun v => u ∈ U v
  have sub : Y ⊆ S := (filter_subset _ _).trans hx
  have r (v) (hv : v ∈ Y) : L ≤ (nbr c S (D u) v).card := by
    obtain ⟨a,p⟩ := mem_filter.mp hv
    have t := h v a (nonempty_iff_ne_empty.mp ⟨_,p⟩)
    obtain ⟨i,e,hit⟩ := F.key v (hx a) (hl.trans_le t)
    apply (t.trans e.ge).trans
    apply card_le_card
    intro y hy
    obtain ⟨ys,ne,col⟩ := mem_nbr.mp (mem_filter.mp hy).1
    exact mem_nbr.mpr ⟨ys,ne,(mem_singleton.mp col).symm ▸ hit u p⟩
  calc
    _ = ∑ _v ∈ Y, L := by simp [load,Y]
    _ ≤ _ := sum_le_sum r
    _ ≤ mass c S (D u) := row_sum_le Subset.rfl sub _ _
    _ ≤ (D u).card*(2*A) := mass_bound _ _ _ _ (fun i _ => F.caps.all i)
    _ ≤ q*(2*A) := Nat.mul_le_mul_right _ (F.lists.size u)
    _ = _ := by ring

lemma floor_bound : b ≤ 100*q^2*b :=
  Nat.le_mul_of_pos_left _ (by have := F.large; positivity)

lemma cap_all (u : V) : load S U u * b ≤ 2*q*A := by
  apply F.cap Subset.rfl F.caps.pos
  intro v hv hn
  exact F.floor_bound.trans (le_of_not_gt (mt (F.high _ hv) hn))

end Links
end Rainbow.Layer
