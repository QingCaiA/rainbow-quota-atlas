import Rainbow.Promote106
import Rainbow.Extend106

open Finset
namespace Rainbow.Crossing
open Nested
open Long (Supply)
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {c : V → V → C} {S T U Y : Finset V} {B : Finset C}
  {E : Finset (V × V)} {d b A h L r N : ℕ}

noncomputable def edges (c : V → V → C) (S : Finset V) (B : Finset C) (T : Finset V) :=
  (T ×ˢ S).filter fun e => e.1 ≠ e.2 ∧ c e.1 e.2 ∈ B

lemma volume (c : V → V → C) (S T : Finset V) (B : Finset C) :
    (edges c S B T).card = ∑ v ∈ T, (nbr c S B v).card := by
  simp only [edges,nbr,card_eq_sum_ones,sum_filter,sum_product]

lemma remove (ts : T ⊆ S) (_ys : Y ⊆ S) (big :
    1000*N+2*(Y.card*S.card) ≤ (edges c S B T).card) :
    ∃ E ⊆ edges c S B T, E.card = 1000*N ∧ ∀ e ∈ E, e.1 ∉ Y ∧ e.2 ∉ Y := by
  let D := edges c S B T
  let R := Y ×ˢ S ∪ S ×ˢ Y
  have size : R.card ≤ 2*(Y.card*S.card) := by
    apply (card_union_le ..).trans
    rw [card_product,card_product,mul_comm S.card,two_mul]
  have u : D.card ≤ (D \ R).card + R.card := card_le_card_sdiff_add_card
  obtain ⟨E,sub,n⟩ := exists_subset_card_eq (show 1000*N ≤ (D \ R).card by
    change _ ≤ D.card at big;omega)
  refine ⟨E,sub.trans sdiff_subset,n,?_⟩
  rintro ⟨x,y⟩ e
  obtain ⟨m,k⟩ := mem_sdiff.mp (sub e)
  obtain ⟨a,b⟩ := mem_product.mp (mem_filter.mp m).1
  exact ⟨fun h => k (mem_union_left _ (mem_product.mpr ⟨h,b⟩)),
    fun h => k (mem_union_right _ (mem_product.mpr ⟨ts a,h⟩))⟩

set_option maxHeartbeats 800000 in
theorem balanced (cap : Caps c S B b A) (hr : 1 ≤ r)
    (ts : T ⊆ S) (tu : T ⊆ U) (high : ∀ v ∈ T, Supply c S v r (L+6))
    (weak : ∀ v ∈ S, Supply c S v r L → v ∈ U)
    (wd : Ranks.width L*b ≤ d)
    (cover : ∀ v ∈ U, d < (nbr c S B v).card → v ∈ Y)
    (es : E ⊆ edges c S B T) (away : ∀ e ∈ E, e.1 ∉ Y ∧ e.2 ∉ Y) :
    E ⊆ pairs c S B ∧ (∀ e ∈ E, e.1 ∈ T) ∧
      MapCap E Prod.fst S d ∧ MapCap E Prod.snd S d := by
  have atE (e) (he : e ∈ E) : e.1 ∈ T ∧ e.2 ∈ S ∧ e.1 ≠ e.2 ∧ c e.1 e.2 ∈ B := by
    obtain ⟨m,p⟩ := mem_filter.mp (es he)
    exact ⟨(mem_product.mp m).1,(mem_product.mp m).2,p⟩
  refine ⟨fun e he => mem_pairs.mpr ⟨ts (atE _ he).1,(atE _ he).2⟩,
    fun _ he => (atE _ he).1,⟨fun _ he => ts (atE _ he).1,?_⟩,⟨fun _ he => (atE _ he).2.1,?_⟩⟩
  · intro v
    by_contra! big
    obtain ⟨e,he⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) big)
    obtain ⟨m,g⟩ := mem_filter.mp he
    apply (away e m).1
    rw [g]
    apply cover v (g ▸ tu (atE e m).1)
    apply big.trans_le
    apply card_le_card_of_injOn Prod.snd
    · intro i hi
      obtain ⟨p,h⟩ := mem_filter.mp hi
      rw [← h]
      exact mem_nbr.mpr (atE _ p).2
    exact fun _ a _ b e => Prod.ext ((mem_filter.mp a).2.trans (mem_filter.mp b).2.symm) e
  intro v
  by_contra! big
  let I := E.filter fun e => e.2=v
  obtain ⟨e,he⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) big)
  obtain ⟨m,g⟩ := mem_filter.mp he
  have vs : v ∈ S := g ▸ (atE e m).2.1
  let D := I.image Prod.fst
  have ct : d < D.card := by
    rw [show D = I.image Prod.fst from rfl,card_image_of_injOn]
    · exact big
    exact fun _ a _ b e => Prod.ext e ((mem_filter.mp a).2.trans (mem_filter.mp b).2.symm)
  have sub : D ⊆ nbr c S B v ∩ T := by
    intro u hu
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
    obtain ⟨p,a⟩ := mem_filter.mp hz
    obtain ⟨t,_,ne,k⟩ := atE _ p
    rw [← a]
    exact mem_inter.mpr ⟨mem_nbr.mpr ⟨ts t,ne.symm,by rw [cap.sym];exact k⟩,t⟩
  have use := sub.trans inter_subset_left
  have arm := promote cap hr vs use (fun y hy => high y (mem_inter.mp (sub hy)).2) (wd.trans_lt ct)
  exact (away e m).2 (by rw [g];exact cover _ (weak _ vs arm) (ct.trans_le (card_le_card use)))

end Rainbow.Crossing
