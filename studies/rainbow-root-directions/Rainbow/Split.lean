import Rainbow.Pieces
import Rainbow.Clearing

open Finset
namespace Rainbow.Packing
open Long
variable {k n m t d : ℕ} {bridge : Bool}
  {F : Finset (Fin k)} {j : Fin k} {e : Fin k → ℕ}

lemma select (e : Fin k → ℕ) (mk : m ≤ k) :
    ∃ F : Finset (Fin k), F.card = m ∧ m*(∑ i,e i) ≤ k*∑ i ∈ F,e i := by
  have aux (a : ℕ) (ak : a ≤ k) :
      ∃ F : Finset (Fin k), F.card = a ∧ ∀ i ∉ F, a*e i ≤ ∑ l ∈ F,e l := by
    induction a with
    | zero => exact ⟨∅,rfl,by simp⟩
    | succ a ih =>
      obtain ⟨F,s,p⟩ := ih (by omega)
      obtain ⟨j,hj,max⟩ := exists_max_image Fᶜ e (card_pos.mp (by rw [card_compl,Fintype.card_fin,s];omega))
      have o := mem_compl.mp hj
      refine ⟨insert j F,by rw [card_insert_of_not_mem o,s],?_⟩
      intro i hi
      have b : i ∉ F := fun g => hi (mem_insert_of_mem g)
      rw [sum_insert o,Nat.succ_mul,add_comm]
      exact Nat.add_le_add (max i (mem_compl.mpr b)) (p i b)
  obtain ⟨F,s,p⟩ := aux m mk
  refine ⟨F,s,?_⟩
  have l := sum_le_sum (s:=Fᶜ) (fun i hi => p i (mem_compl.mp hi))
  rw [← mul_sum,sum_const,smul_eq_mul] at l
  rw [← sum_add_sum_compl F e,mul_add]
  apply (Nat.add_le_add_left l _).trans
  rw [← add_mul,← s,card_add_card_compl,Fintype.card_fin]

noncomputable def pool (e : Fin k → ℕ) (F : Finset (Fin k)) (j i : Fin k) :=
  if i=j then ∑ l ∈ F,e l else if i ∈ F then 0 else e i

lemma poolSize (e : Fin k → ℕ) (inF : j ∈ F) : ∑ i,pool e F j i = ∑ i,e i := by
  rw [← sum_add_sum_compl F,← sum_add_sum_compl F e]
  congr 1
  · rw [sum_eq_single_of_mem j inF]
    · simp [pool]
    intro i hi ne
    simp [pool,hi,ne]
  apply sum_congr rfl
  intro i hi
  have o := mem_compl.mp hi
  simp [pool,o,show i ≠ j from fun a => o (a.symm ▸ inF)]

noncomputable def ordered (c : Fin n → Fin n → Fin k) (i : Fin k) :=
  (pairs c univ {i}).filter fun p => p.1 < p.2

lemma twiceOrdered {c : Fin n → Fin n → Fin k} (sc : ∀ x y, c x y = c y x) (i) :
    mass c univ {i} = 2*(ordered c i).card :=
  upper_half _ (by
    intro x y he
    obtain ⟨hx,hy,hn,hc⟩ := mem_pairs.mp he
    exact ⟨mem_pairs.mpr ⟨hy,hx,hn.symm,by rwa [sc]⟩,hn⟩)

lemma mem_ordered {c : Fin n → Fin n → Fin k} {i} {x y : Fin n} :
    (x,y) ∈ ordered c i ↔ x < y ∧ c x y = i := by
  simp only [ordered,mem_filter,mem_pairs,mem_univ,mem_singleton]
  constructor
  · exact fun a => ⟨a.2,a.1.2.2.2⟩
  exact fun a => ⟨⟨trivial,trivial,a.1.ne,a.2⟩,a.1⟩

/-- Refine one label into its original quotas. Every edge whose new colour
is outside the paid set is unchanged. -/
theorem refinePool {c : Fin n → Fin n → Fin k} (inF : j ∈ F)
    (mt : Matches (pool e F j) c) :
    ∃ b, Matches e b ∧ ∀ x y, b x y ∉ F → c x y = b x y := by
  have size (i) : (ordered c i).card = pool e F j i :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) ((twiceOrdered mt.1 i).symm.trans (mt.2 i))
  have pay : (∑ i ∈ F, e i) = (ordered c j).card := by rw [size];simp [pool]
  obtain ⟨f,hf⟩ := assignEdges j e F (ordered c j) pay
  let b := fun x y => if c x y = j then f (min x y,max x y) else c x y
  have sc (x y) : b x y = b y x := by simp only [b,mt.1 x y,min_comm x y,max_comm x y]
  have sz (x y) (h : c x y ≠ j) (a : x < y) : c x y ∉ F := by
    intro g
    have z := size (c x y)
    rw [pool,if_neg h,if_pos g] at z
    exact (not_lt_of_ge z.le) (card_pos.mpr ⟨(x,y),mem_ordered.mpr ⟨a,rfl⟩⟩)
  have paid (x y) (h : c x y = j) (a : x < y) : f (x,y) ∈ F := by
    by_contra no
    have z := hf (f (x,y))
    rw [if_neg no] at z
    exact (not_lt_of_ge z.le) (card_pos.mpr ⟨(x,y),mem_filter.mpr ⟨mem_ordered.mpr ⟨a,h⟩,rfl⟩⟩)
  let b' := fun x y => if x=y then j else b x y
  have sym (x y) : b' x y = b' y x := by simp only [b',eq_comm,sc]
  have same (x y) (lt : x < y) : b' x y = if c x y = j then f (x,y) else c x y := by
    simp [b',b,lt.ne,min_eq_left lt.le,max_eq_right lt.le]
  refine ⟨b',⟨sym,?_⟩,?_⟩
  · intro i
    rw [twiceOrdered sym]
    congr 1
    by_cases g : i ∈ F
    · have eq : ordered b' i = (ordered c j).filter fun p => f p = i := by
        ext ⟨x,y⟩
        rw [mem_ordered,mem_filter,mem_ordered]
        by_cases lt : x < y
        · rw [same x y lt]
          by_cases h : c x y = j
          · simp [h,lt]
          have ne : c x y ≠ i := fun e => sz _ _ h lt (e.symm ▸ g)
          simp [h,ne]
        simp [lt]
      rw [eq,hf,if_pos g]
    have eq : ordered b' i = ordered c i := by
      ext ⟨x,y⟩
      rw [mem_ordered,mem_ordered]
      by_cases lt : x < y
      · rw [same x y lt]
        by_cases z : c x y = j
        · have ne : f (x,y) ≠ i := fun e => g (e ▸ paid _ _ z lt)
          have ij : i ≠ j := fun a => g (a.symm ▸ inF)
          simp [z,ne,Ne.symm ij]
        rw [if_neg z]
      simp [lt]
    rw [eq,size,pool,if_neg (show i ≠ j from fun e => g (e.symm ▸ inF)),if_neg g]
  have up (x y) (a : x < y) (o : b' x y ∉ F) : c x y = b' x y := by
    rw [same x y a] at o ⊢
    split at o <;> rename_i h
    · exact (o (paid _ _ h a)).elim
    rw [if_neg h]
  intro x y h
  rcases lt_trichotomy x y with l|rfl|l
  · exact up _ _ l h
  · exact (h (by simpa [b'] using inF)).elim
  rw [sym,mt.1]
  exact up _ _ l (by rwa [sym])

def Stops (d : ℕ) (bridge : Bool) (t : ℕ) (c : Fin n → Fin n → Fin k) :=
  ∃ F : Finset (Fin k), F.card ≤ t ∧ ∀ T P, Piece c univ d bridge T P → ¬Disjoint P F

lemma Stops.bound {c : Fin n → Fin n → Fin k} (st : Stops d bridge m c)
    {T P} (p : Pack c univ d bridge t T P) : t ≤ m := by
  obtain ⟨_,s,h⟩ := st
  exact ((hit h p).trans (card_le_card inter_subset_right)).trans s

theorem poolCover (inF : j ∈ F) {c : Fin n → Fin n → Fin k}
    (mt : Matches (pool e F j) c) (cover : ∀ T P, Piece c univ d bridge T P → j ∈ P) :
    ∃ b : Fin n → Fin n → Fin k, Matches e b ∧ Stops d bridge F.card b := by
  obtain ⟨b,q,same⟩ := refinePool inF mt
  refine ⟨b,q,F,le_rfl,?_⟩
  intro T P g dis
  have p := g.keep (b:=c) fun x y m => same x y (disjoint_left.mp dis m)
  exact disjoint_left.mp dis (cover _ _ p) inF

end Rainbow.Packing
