import Rainbow.UpperCuts
import Rainbow.Counts
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sort
import Mathlib.Order.Interval.Finset.Fin

/-! Selected allocation lemmas from QingCaiA/rainbow-defect at
b2be428c3744b266f1b0236a9518311f728040b3. MIT, copyright 2026 QingCaiA.
The rectangle, unequal row, accounting and stripe proofs are inherited.
Only the necessary declarations are retained and the stripe namespace is
renamed Stripe66 to avoid collisions with the chain modules. -/

open Finset
namespace Rainbow.Rectangle
open Cuts

variable {k : ℕ} {V W : Type*} [DecidableEq V] [DecidableEq W]

noncomputable def live (w : Money k) : Finset (Fin k) := univ.filter fun i => 0 < w i

theorem mem_live {w : Money k} {i : Fin k} : i ∈ live w ↔ 0 < w i := by
  simp [live]

theorem total_live (w : Money k) : (∑ i ∈ live w, w i) = ∑ i, w i :=
  sum_subset (subset_univ _) (by
    intro i _ h
    exact Nat.eq_zero_of_not_pos (mt mem_live.mpr h))
end Rainbow.Rectangle

namespace Rainbow.Unequal
open Finset Cuts Rectangle
variable {k b : ℕ} {I : Type*} {U : Finset I} {w : Money k} {m : I → ℕ}

/-- When the number of positive quotas is tight we have to exhaust
at least one of them. The choice of the row is part of the conclusion. -/
private theorem select (ne : U.Nonempty) (hb : 0 < b)
    (width : ∀ x ∈ U, b ≤ m x ∧ m x ≤ 2*b)
    (sum : (∑ i, w i) = ∑ x ∈ U, m x) (few : (live w).card ≤ U.card) :
    ∃ x ∈ U, ∃ (i j : Fin k) (d : ℕ),
      d ≤ m x ∧ d ≤ w i ∧ m x-d ≤ spend w i d j ∧
      ((live w).card < U.card ∨ (i ∈ live w ∧ d = w i)) := by
  obtain ⟨y,hy,lo⟩ := exists_min_image U m ne
  obtain ⟨z,hz,hi⟩ := exists_max_image U m ne
  have pos := (width y hy).1
  have enough : ∃ j ∈ live w, m y ≤ w j := by
    by_contra! bad
    have a : (∑ i ∈ live w, w i) ≤ ∑ _i ∈ live w, (m y-1) :=
      sum_le_sum fun i h => by have := bad i h; omega
    have c : (∑ _x ∈ U, m y) ≤ ∑ x ∈ U, m x := sum_le_sum lo
    rw [total_live,sum_const,smul_eq_mul,sum] at a
    rw [sum_const,smul_eq_mul] at c
    have d := (c.trans a).trans (Nat.mul_le_mul_right _ few)
    exact not_le_of_gt (Nat.mul_lt_mul_of_pos_left (show m y-1 < m y by omega)
      (card_pos.mpr ne)) d
  obtain ⟨j,hj,big⟩ := enough
  rcases few.lt_or_eq with spare|tight
  · exact ⟨y,hy,j,j,m y,le_rfl,big,by simp,Or.inl spare⟩
  by_cases h : ∃ i ∈ live w, w i < m y
  · obtain ⟨i,hi',small⟩ := h
    have diff : j ≠ i := by rintro rfl; omega
    exact ⟨y,hy,i,j,w i,small.le,le_rfl,by simp [spend,diff]; omega,
      Or.inr ⟨hi',rfl⟩⟩
  push_neg at h
  have billable : ∃ i ∈ live w, w i ≤ m z := by
    by_contra! bad
    have a := sum_lt_sum_of_nonempty (s := live w) (f := fun _ => m z) (g := w)
      ⟨j,hj⟩ bad
    have c : (∑ x ∈ U, m x) ≤ ∑ _x ∈ U, m z := sum_le_sum hi
    rw [total_live,sum_const,smul_eq_mul,sum,tight] at a
    rw [sum_const,smul_eq_mul] at c
    exact not_le_of_gt a c
  obtain ⟨i,hi',small⟩ := billable
  by_cases eq : m z = w i
  · exact ⟨z,hz,i,i,w i,small,le_rfl,by rw [eq]; simp,Or.inr ⟨hi',rfl⟩⟩
  have distinct : ∃ a ∈ live w, a ≠ i := by
    by_contra! bad
    have s : live w = {i} := eq_singleton_iff_unique_mem.mpr ⟨hi',bad⟩
    have f : m z ≤ ∑ x ∈ U, m x := single_le_sum (fun _ _ => Nat.zero_le _) hz
    rw [← sum,← total_live,s,sum_singleton] at f
    omega
  obtain ⟨a,ha,diff⟩ := distinct
  refine ⟨z,hz,i,a,w i,small,le_rfl,?_,Or.inr ⟨hi',rfl⟩⟩
  have := h i hi'
  have := h a ha
  have := (width z hz).2
  simp [spend,diff]
  omega

theorem debit [DecidableEq I] (ne : U.Nonempty) (hb : 0 < b)
    (width : ∀ x ∈ U, b ≤ m x ∧ m x ≤ 2*b)
    (sum : (∑ i, w i) = ∑ x ∈ U, m x) (few : (live w).card ≤ U.card) :
    ∃ x ∈ U, ∃ (i j : Fin k) (d : ℕ) (v : Money k),
      d ≤ b ∧ (∑ a, v a) = ∑ z ∈ U.erase x, m z ∧
      (live v).card ≤ (U.erase x).card ∧
      ∀ a, w a = v a + (if a = i then d else 0) + (if a = j then m x-d else 0) := by
  obtain ⟨x,hx,i,j,d,hd,hi,hj,remove⟩ := select ne hb width sum few
  let u := spend w i d
  let v := spend u j (m x-d)
  have val : (∑ a, v a) = ∑ z ∈ U.erase x, m z := by
    have hu : (∑ a, u a) + d = ∑ a, w a := spent hi
    have hv : (∑ a, v a) + (m x-d) = ∑ a, u a := spent hj
    have := sum_erase_add U m hx
    omega
  have short : (live v).card ≤ (U.erase x).card := by
    have sub : live v ⊆ live w := fun a ha =>
      mem_live.mpr (((mem_live.mp ha).trans_le (show v a ≤ u a from Nat.sub_le _ _)).trans_le
        (Nat.sub_le _ _))
    have := card_erase_add_one hx
    rcases remove with h|⟨mem,rfl⟩
    · have := card_le_card sub
      omega
    have less : live v ⊆ (live w).erase i := by
      intro a ha
      refine mem_erase.mpr ⟨?_,sub ha⟩
      rintro rfl
      have pos := mem_live.mp ha
      simp [v,u,spend] at pos
    have := card_le_card less
    have := card_erase_add_one mem
    omega
  have cost (a : Fin k) :
      w a = v a + (if a = i then d else 0) + (if a = j then m x-d else 0) := by
    have hu : u a + (if a = i then d else 0) = w a := refund hi a
    have hv : v a + (if a = j then m x-d else 0) = u a := refund hj a
    omega
  by_cases h : d ≤ b
  · exact ⟨x,hx,i,j,d,v,h,val,short,cost⟩
  have := (width x hx).2
  refine ⟨x,hx,j,i,m x-d,v,by omega,val,short,fun a => ?_⟩
  rw [show m x-(m x-d) = d by omega]
  have := cost a
  omega
end Rainbow.Unequal

namespace Rainbow.Unequal
open Finset Cuts Rectangle
variable {k b : ℕ} {I : Type*} [DecidableEq I] {U : Finset I} {w : Money k}

theorem assign (hk : 1 ≤ k) (hb : 0 < b)
    (a : I → ℕ) (h : ∀ x ∈ U, a x ≤ b)
    (sum : (∑ i, w i) = ∑ x ∈ U, (a x + b)) (few : (live w).card ≤ U.card) :
    ∃ (p s : I → Fin k) (d : I → ℕ), (∀ x ∈ U, d x ≤ b) ∧
      ∀ i, w i = ∑ x ∈ U,
        ((if i = s x then d x else 0) + (if i = p x then a x + b - d x else 0)) := by
  induction U using Finset.strongInductionOn generalizing w with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl|ne
    · refine ⟨fun _ => ⟨0,hk⟩,fun _ => ⟨0,hk⟩,fun _ => 0,by simp,fun i => ?_⟩
      have := single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (mem_univ i)
      rw [sum,sum_empty] at this
      rw [sum_empty]
      omega
    obtain ⟨x,hx,i,j,t,v,ht,hv,fv,cost⟩ := debit ne hb (m := fun x => a x + b)
      (fun x hx => by have := h x hx; dsimp; omega) sum few
    obtain ⟨p,s,d,lim,eq⟩ := ih _ (erase_ssubset hx)
      (fun z hz => h z (mem_erase.mp hz).2) hv fv
    refine ⟨Function.update p x j,Function.update s x i,Function.update d x t,?_,?_⟩
    · intro z hz
      by_cases e : z = x
      · subst z; rw [Function.update_self]; exact ht
      simpa [e] using lim z (mem_erase.mpr ⟨e,hz⟩)
    intro c
    rw [cost c,eq c,← sum_erase_add _ _ hx]
    simp only [Function.update_self,add_assoc]
    congr 1
    apply sum_congr rfl
    intro z hz
    simp only [Function.update_of_ne (mem_erase.mp hz).1]
end Rainbow.Unequal

namespace Rainbow.Book
variable {X Y I C : Type*} [LinearOrder X] [LinearOrder I]
noncomputable def paint (p : X → C) (v' : Y → I) (q' : I → C) (f : X → Y → C)
    (x y : X ⊕ Y) : C :=
  Sum.elim (fun a => Sum.elim (fun b => p (min a b)) (f a) y)
    (fun a => Sum.elim (fun b => f b a) (fun b => q' (min (v' a) (v' b))) y) x

theorem paint_sym (p : X → C) (v' : Y → I) (q' : I → C) (f : X → Y → C)
    (x y : X ⊕ Y) : paint p v' q' f x y = paint p v' q' f y x := by
  cases x <;> cases y <;> simp [paint,min_comm]
end Rainbow.Book

namespace Rainbow.Book
open Cuts
variable {k n t h K : ℕ} {X Y I : Type*}
set_option linter.unusedSectionVars false

variable [Fintype X] [LinearOrder X] [Fintype I] [LinearOrder I]

noncomputable def price (g : X → I) (i : I) : ℕ :=
  ∑ x, ∑ y, if x < y ∧ min (g x) (g y) = i then 1 else 0

noncomputable def bill (U : Finset I) (m : I → ℕ) (p : I → Fin k) (j : Fin k) :=
  ∑ x ∈ U, if p x = j then m x else 0

noncomputable def hits {V : Type*} [DecidableEq V] (j : Fin k) (c : V → V → Fin k) (x y : V) :=
  if x ≠ y ∧ c x y = j then 1 else 0

lemma mass_eq {V : Type*} [Fintype V] [DecidableEq V] (c : V → V → Fin k) (j : Fin k) :
    mass c univ {j} = ∑ x, ∑ y, hits j c x y := by
  simp only [mass,pairs,card_filter,sum_product,mem_singleton,hits]

lemma twice_forward (f : X → X → ℕ) (sym : ∀ x y, f x y = f y x) :
    (∑ x, ∑ y, if x ≠ y then f x y else 0) =
      2*(∑ x, ∑ y, if x < y then f x y else 0) := by
  rw [two_mul]
  conv_rhs => rhs; rw [sum_comm]
  simp only [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  rcases lt_trichotomy x y with h'|h'|h'
  · simp [h',ne_of_lt h',not_lt_of_ge h'.le]
  · simp [h']
  · simp [h',ne_of_gt h',not_lt_of_ge h'.le,sym x y]

lemma internal (g : X → I) (p : I → Fin k) (j : Fin k) :
    (∑ x, ∑ y, hits j (fun a b => p (min (g a) (g b))) x y) =
      2 * bill univ (price g) p j := by
  let f (x y : X) := if p (min (g x) (g y)) = j then 1 else 0
  have eq (x y : X) : hits j (fun a b => p (min (g a) (g b))) x y =
      if x ≠ y then f x y else 0 := by
    unfold hits f
    by_cases h : x = y <;> simp [h]
  simp_rw [eq]
  rw [twice_forward f (by intro x y; simp [f,min_comm])]
  congr 1
  unfold bill price
  have e (i : I) : (if p i = j then (∑ x, ∑ y, if x < y ∧ min (g x) (g y) = i then 1 else 0) else 0) =
      ∑ x, ∑ y, if p i = j then (if x < y ∧ min (g x) (g y) = i then 1 else 0) else 0 := by
    by_cases h : p i = j <;> simp [h]
  simp_rw [e]
  rw [sum_comm (s := (univ : Finset I))]
  apply sum_congr rfl
  intro x _
  rw [sum_comm (s := (univ : Finset I))]
  apply sum_congr rfl
  intro y _
  rw [sum_eq_single (min (g x) (g y))]
  · by_cases a : x < y <;> simp [f,a]
  · intro i _ ne
    simp [Ne.symm ne]
  · simp

lemma total_price (g : X → I) :
    (∑ i, price g i) = edges (Fintype.card X) := by
  have e : (∑ i, price g i) = ∑ x : X, ∑ y : X, if x < y then 1 else 0 := by
    unfold price
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    rw [sum_comm]
    apply sum_congr rfl
    intro y _
    by_cases h : x < y <;> simp [h]
  have a := twice_forward (fun _ _ : X => 1) (fun _ _ => rfl)
  have b : (∑ x : X, ∑ y : X, if x ≠ y then 1 else 0) + Fintype.card X =
      Fintype.card X * Fintype.card X := by
    have t' : (∑ x : X, ∑ y : X, if x = y then 1 else 0) = Fintype.card X := by simp
    conv_lhs => rhs; rw [← t']
    simp only [← sum_add_distrib]
    have q (x y : X) : (if x ≠ y then 1 else 0) + (if x = y then 1 else 0) = 1 := by
      by_cases h : x = y <;> simp [h]
    simp only [q,sum_const,card_univ,smul_eq_mul,mul_one]
  dsimp only at a
  rw [e]
  have := twice (Fintype.card X)
  omega

lemma star_price (x : X) : price (fun x : X => x) x =
    (univ.filter fun y => x < y).card := by
  unfold price
  rw [sum_eq_single x]
  · rw [card_filter]
    apply sum_congr rfl
    intro y _
    by_cases h : x < y
    · simp [h,min_eq_left h.le]
    · simp [h]
  · intro y _ ne
    apply sum_eq_zero
    intro z _
    by_cases h : y < z
    · simp [h,min_eq_left h.le,ne]
    · simp [h]
  · simp
end Rainbow.Book

namespace Rainbow.Book
open Cuts
variable {k n t h K : ℕ} {X Y I : Type*}
set_option linter.unusedSectionVars false

variable [Fintype X] [LinearOrder X] [Fintype I] [LinearOrder I]

theorem pay {R : ℕ} (hk : 1 ≤ k) (m : I → ℕ) (w : Money k) (U : Finset I)
    (up : ∀ x ∈ U, ∀ y, x < y → y ∈ U)
    (sum : (∑ i, w i) = (∑ x ∈ U, m x) + R)
    (ok : ∀ Z : Finset I, (∀ x ∈ Z, ∀ y, x < y → y ∈ Z) → ∀ x ∈ Z,
      k*m x ≤ (∑ z ∈ Z, m z)+R) :
    ∃ (p : I → Fin k) (w' : Money k), (∑ i, w' i) = R ∧
      ∀ i, w i = bill U m p i + w' i := by
  induction U using Finset.strongInductionOn generalizing w with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl|ne
    · exact ⟨fun _ => ⟨0,hk⟩,w,by simpa using sum,by simp [bill]⟩
    let x := U.min' ne
    have hx : x ∈ U := min'_mem _ _
    have ex : ∃ i, m x ≤ w i := by
      by_contra! no
      have a := sum_lt_sum (s := (univ : Finset (Fin k))) (f := w)
        (g := fun _ => m x) (fun i _ => (no i).le) ⟨⟨0,hk⟩,mem_univ _,no _⟩
      rw [sum,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at a
      exact (not_lt_of_ge (ok U up x hx)) a
    obtain ⟨j,hj⟩ := ex
    have up' : ∀ z ∈ U.erase x, ∀ y, z < y → y ∈ U.erase x := by
      intro z hz y lt
      have a := (mem_erase.mp hz).2
      have h : x ≤ z := min'_le _ _ a
      exact mem_erase.mpr ⟨ne_of_gt (h.trans_lt lt),up z a y lt⟩
    have sum' : (∑ i, spend w j (m x) i) = (∑ z ∈ U.erase x, m z)+R := by
      have := spent hj
      have := sum_erase_add U m hx
      omega
    obtain ⟨p,v,sv,eq⟩ := ih (U.erase x) (erase_ssubset hx) _ up' sum'
    let f := Function.update p x j
    refine ⟨f,v,sv,?_⟩
    intro i
    have h : bill U m f i = bill (U.erase x) m p i + if i = j then m x else 0 := by
      unfold bill
      rw [← sum_erase_add _ _ hx]
      congr 1
      · apply sum_congr rfl
        intro z hz
        simp [f,(mem_erase.mp hz).1]
      · simp [f,eq_comm]
    rw [h]
    have := refund hj i
    have := eq i
    omega
end Rainbow.Book

namespace Rainbow.Book
open Cuts
variable {k n t h K : ℕ} {X Y I : Type*}
set_option linter.unusedSectionVars false

variable [Fintype X] [Fintype Y] [LinearOrder X] [LinearOrder Y] [LinearOrder I] [Fintype I]

theorem paint_mass (p : X → Fin k) (v : Y → I) (q : I → Fin k)
    (f : X → Y → Fin k) (j : Fin k) :
    mass (paint p v q f) univ {j} =
    2*bill univ (price (fun x : X => x)) p j + 2*bill univ (price v) q j +
      2*(∑ x, ∑ y, if f x y = j then 1 else 0) := by
  rw [mass_eq]
  simp only [Fintype.sum_sum_type,sum_add_distrib]
  have a (x : X) (z : X) :
      hits j (paint p v q f) (.inl x) (.inl z) = hits j (fun x z => p (min x z)) x z := by
    simp [hits,paint]
  have b (y : Y) (z : Y) :
      hits j (paint p v q f) (.inr y) (.inr z) = hits j (fun y z => q (min (v y) (v z))) y z := by
    simp [hits,paint]
  have l' (x : X) (y : Y) :
      hits j (paint p v q f) (.inl x) (.inr y) = if f x y = j then 1 else 0 := by
    simp [hits,paint]
  have r' (y : Y) (x : X) :
      hits j (paint p v q f) (.inr y) (.inl x) = if f x y = j then 1 else 0 := by
    simp [hits,paint]
  simp_rw [a,b,l',r']
  rw [internal (fun x : X => x) p j,internal v q j,
    sum_comm (s := (univ : Finset Y)) (t := (univ : Finset X))]
  omega
end Rainbow.Book

namespace Rainbow.Unequal
theorem transport {U V C : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] [DecidableEq C] (e : V ≃ U) (c : U → U → C) (i : C) :
    mass (fun x y => c (e x) (e y)) univ {i} = mass c univ {i} := by
  apply card_bijective (Equiv.prodCongr e e) (Equiv.prodCongr e e).bijective
  rintro ⟨x,y⟩
  simp

end Rainbow.Unequal

/-! Complementary right stars make the row totals equal, so the second
shares can be sorted *after* allocating arbitrary prescribed quotas. -/
noncomputable section
namespace Rainbow.Stripe66
open Finset Book Cuts
variable {k b : ℕ}

private lemma star {n : ℕ} (x : Fin n) :
    price (fun z : Fin n => z) x = n-1-x.val := by
  rw [star_price, ← Fin.card_Ioi x]
  congr 1
  ext
  simp

noncomputable def stripe (p s : Fin k → Fin k) (d : Fin k → ℕ) (x : Fin k) (y : Fin b) :=
  if y.val < d x then s x else p x

private lemma strip_cost (p s : Fin k → Fin k) (d : Fin k → ℕ) (x : Fin k)
    (h : d x ≤ b) (j : Fin k) :
    (∑ y : Fin b, if stripe p s d x y = j then 1 else 0) =
      (if j = s x then d x else 0) + (if j = p x then b-d x else 0) := by
  let S := univ.filter fun y : Fin b => y.val < d x
  have hs : S.card = d x := by
    rcases h.lt_or_eq with lt|eq
    · have e : S = Iio (⟨d x,lt⟩ : Fin b) := by ext; simp [S,Fin.lt_def]
      rw [e,Fin.card_Iio]
    · have e : S = univ := by ext y; simp [S,eq,y.isLt]
      simp [e,eq]
  rw [← sum_add_sum_compl S]
  have a : (∑ y ∈ S, if stripe p s d x y = j then 1 else 0) =
      ∑ _y ∈ S, if j = s x then 1 else 0 :=
    sum_congr rfl fun y hy => by simp [stripe,(mem_filter.mp hy).2,eq_comm]
  have u : (∑ y ∈ Sᶜ, if stripe p s d x y = j then 1 else 0) =
      ∑ _y ∈ Sᶜ, if j = p x then 1 else 0 := by
    apply sum_congr rfl
    intro y hy
    have no : ¬ y.val < d x := fun lt => mem_compl.mp hy (mem_filter.mpr ⟨mem_univ _,lt⟩)
    simp [stripe,no,eq_comm]
  rw [a,u]
  split_ifs <;> simp [card_compl,hs]

private lemma arrange (d : Fin k → ℕ) : ∃ e : Equiv.Perm (Fin k), Monotone (d ∘ e) := by
  let key := fun i : Fin k => d i * k + i.val
  have cmp {i j} (lt : d i < d j) : key i < key j := by
    have h := Nat.mul_le_mul_right k lt
    rw [Nat.succ_mul] at h
    dsimp [key]
    omega
  have inj : Function.Injective key := by
    intro i j h
    rcases lt_trichotomy (d i) (d j) with l|e|l
    · exact (ne_of_lt (cmp l) h).elim
    · dsimp [key] at h
      rw [e] at h
      omega
    exact (ne_of_lt (cmp l) h.symm).elim
  let S := univ.image key
  let g := S.orderIsoOfFin (show S.card = k by simp [S,card_image_of_injective _ inj])
  have ex (i : Fin k) : ∃ j, key j = (g i).val := by
    obtain ⟨j,_,h⟩ := mem_image.mp (g i).property
    exact ⟨j,h⟩
  choose f hf using ex
  have fi : Function.Injective f := by
    intro i j eq
    exact g.injective (Subtype.ext (by rw [← hf,← hf,eq]))
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨fi,rfl⟩),?_⟩
  intro i j le
  change d (f i) ≤ d (f j)
  by_contra! lt
  have a := cmp lt
  rw [hf,hf] at a
  exact not_lt_of_ge (show (g i).val ≤ (g j).val from g.monotone le) a

private lemma sorted (hk : 1 ≤ k) (size : k ≤ b) (w : Money k)
    (sum : (∑ i,w i) = k*(k-1+b)) :
    ∃ (p s : Fin k → Fin k) (d : Fin k → ℕ), Monotone d ∧
      ∀ j, w j = bill univ (fun _ => k-1) p j +
        ∑ x, ∑ y : Fin b, if stripe p s d x y = j then 1 else 0 := by
  obtain ⟨p,s,d,lim,eq⟩ := Unequal.assign hk (show 0 < b by omega)
    (U := (univ : Finset (Fin k))) (w := w) (fun _ => k-1) (by intros;dsimp;omega)
    (by simpa using sum) (card_le_card (subset_univ _))
  obtain ⟨e,mono⟩ := arrange d
  refine ⟨p ∘ e,s ∘ e,d ∘ e,mono,fun j => ?_⟩
  rw [eq,← (Equiv.sum_comp e _)]
  unfold bill
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  have h := lim (e x) (mem_univ _)
  rw [strip_cost _ _ (d ∘ e) x h]
  simp only [Function.comp_apply]
  by_cases u : j = p (e x)
  · simp only [u,if_true]; omega
  simp only [u,Ne.symm u,if_false]; omega

private lemma partition {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    {f : A → B} (inj : Function.Injective f) (g : B → ℕ) :
    (∑ y, g y) = (∑ y, if y ∈ univ.image f then 0 else g y) + ∑ x, g (f x) := by
  let S := univ.image f
  have h : (∑ y, if y ∈ S then 0 else g y) = ∑ y ∈ Sᶜ, g y := by
    rw [← sum_add_sum_compl S]
    have a : (∑ y ∈ S, if y ∈ S then 0 else g y) = 0 :=
      sum_eq_zero fun _ hy => if_pos hy
    rw [a,zero_add]
    exact sum_congr rfl fun y hy => if_neg (mem_compl.mp hy)
  have a : (∑ y ∈ S, g y) = ∑ x, g (f x) := sum_image inj.injOn
  rw [h,← a,add_comm,sum_add_sum_compl]

/-- The two primary stars paired with row i have sizes k-1-i and i.
Every row now costs k-1+b including its crossing edges. -/
theorem allocate (hk : 1 ≤ k) (size : k ≤ b) (w : Money k)
    (sum : (∑ i,w i) = edges (k+b)) :
    ∃ (p s : Fin k → Fin k) (q : Fin b → Fin k) (d : Fin k → ℕ), Monotone d ∧
      ∀ j, mass (paint p (fun y : Fin b => y) q (stripe p s d)) univ {j} = 2*w j := by
  let f : Fin k → Fin b := fun x => ⟨b-1-x.val,by omega⟩
  have inj : Function.Injective f := by intro x y e; have := congrArg Fin.val e; dsimp [f] at this; omega
  let a := price (fun x : Fin k => x)
  let g := price (fun y : Fin b => y)
  let m := fun y => if y ∈ univ.image f then 0 else g y
  have pair (x) : a x + g (f x) = k-1 := by
    unfold a g
    rw [star,star]
    dsimp [f]
    omega
  have total : (∑ x,a x) + (∑ y,g y) = (∑ y,m y) + k*(k-1) := by
    have h : (∑ x,a x) + (∑ x,g (f x)) = k*(k-1) := by
      rw [← sum_add_distrib]; simp [pair]
    have h' : (∑ y,g y) = (∑ y,m y) + ∑ x,g (f x) := partition inj g
    omega
  have all : (∑ i,w i) = (∑ y,m y) + k*(k-1+b) := by
    unfold a g at total
    rw [total_price,total_price,Fintype.card_fin,Fintype.card_fin] at total
    rw [sum,cross,mul_add]
    omega
  have ok (Z : Finset (Fin b)) (_ : ∀ x ∈ Z, ∀ y, x < y → y ∈ Z)
      (z : Fin b) (_ : z ∈ Z) : k*m z ≤ (∑ u ∈ Z, m u) + k*(k-1+b) := by
    apply le_add_left
    apply Nat.mul_le_mul_left
    unfold m g
    rw [star]
    split <;> omega
  obtain ⟨q,v,sv,cost⟩ := pay hk m w univ (fun _ _ _ _ => mem_univ _) all ok
  obtain ⟨p,s,d,mono,eq⟩ := sorted hk size v sv
  let r : Fin b → Fin k := Function.extend f p q
  refine ⟨p,s,r,d,mono,fun j => ?_⟩
  have pm : mass (paint p (fun y : Fin b => y) r (stripe p s d)) univ {j} =
      2*bill univ a p j + 2*bill univ g r j +
        2*(∑ x, ∑ y : Fin b, if stripe p s d x y = j then 1 else 0) := by
    convert paint_mass p (fun y : Fin b => y) r (stripe p s d) j using 1
    unfold mass pairs
    congr 1
    ext e
    simp
  have bills : bill univ a p j + bill univ g r j =
      bill univ m q j + bill univ (fun _ => k-1) p j := by
    unfold bill
    rw [partition inj (fun y => if r y = j then g y else 0)]
    have out (y : Fin b) :
        (if y ∈ univ.image f then 0 else if r y = j then g y else 0) =
        if q y = j then m y else 0 := by
      by_cases h : y ∈ univ.image f
      · simp only [m,if_pos h,ite_self]
      have no : ¬ ∃ x, f x = y := by simpa using h
      simp [r,Function.extend,m,h,no]
    simp_rw [out]
    rw [add_left_comm,← sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro x _
    have rf : r (f x) = p x := inj.extend_apply _ _ _
    by_cases e : p x = j <;> simp [rf,e,pair]
  rw [pm,cost j,eq j]
  omega
end Rainbow.Stripe66
