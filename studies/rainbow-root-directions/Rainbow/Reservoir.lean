import Rainbow.Mask
import Rainbow.RootCriterion

open Finset
namespace Rainbow.Packing
open Long
variable {n k r d h L R : ℕ} {e : Fin k → ℕ}
  {c : Fin n → Fin n → Fin k} {S : Finset (Fin n)} {F : Finset (Fin k)}

noncomputable def bulk (L R d : ℕ) := scale L R (4*d+2)
noncomputable def widthAt (L R d : ℕ) := amount L R d 0
noncomputable def ceilingAt (L R d : ℕ) := bulk L R d * R^4

def Stock (r d L R n : ℕ) (e : Fin k → ℕ) :=
  n ≤ scale L R (4*d+4) ∧ (∀ i, e i ≤ ceilingAt L R d) ∧
  ∀ i ≤ d, 1 ≤ i → ∃ B : Finset (Fin k),
    B.card = (coefficient r+6)*bulk L R d ∧ ∀ l ∈ B, e l = amount L R d i

lemma total (mt : Matches e c) (B : Finset (Fin k)) :
    mass c univ B = 2*∑ i ∈ B, e i := by
  rw [mass_sum,mul_sum]
  exact sum_congr rfl fun i _ => mt.2 i

lemma capMass (mt : Matches e c) {A : ℕ} (cap : ∀ i, e i ≤ A) (F : Finset (Fin k)) :
    mass c univ F ≤ 2*(F.card*A) := by
  rw [total mt]
  apply Nat.mul_le_mul_left
  simpa only [sum_const,smul_eq_mul] using sum_le_sum (s:=F) (fun i _ => cap i)

lemma fromStock (hk : 1 ≤ k) (dr : d ≤ r) (pd : 1 ≤ d) (pl : 1 ≤ L) (pr : 1 ≤ R)
    (hroom : h+1 ≤ budget r d) (st : Stock r d L R n e) (mt : Matches e c)
    (loss : n-S.card ≤ 4*widthAt L R d) (few : F.card < L) :
    ∃ v ∈ S, Fresh c S F v d h := by
  let j : Fin k := ⟨0,hk⟩
  let G := insert j F
  let b := mask c G j
  have jg : j ∈ G := mem_insert_self ..
  have size : G.card ≤ L := (card_insert_le ..).trans few
  have sym (x y) : b x y = b y x := by simp only [b,mask,mt.1 x y]
  have cost : L*ceilingAt L R d = peak L R d := by
    unfold ceilingAt bulk scale peak
    rw [mul_assoc L (R^_),← pow_add,show 4*d+2+4=4*d+6 by omega]
    ring
  have cap (i) : mass b S {i} ≤ 2*peak L R d := by
    apply (mass_mono (subset_univ S) Subset.rfl).trans
    rw [← cost,show b = mask c G j from rfl,mask_mass jg]
    split_ifs
    · exact (capMass mt st.2.1 G).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ size))
    · exact Nat.zero_le _
    rw [mt.2]
    exact Nat.mul_le_mul_left _ ((st.2.1 i).trans (Nat.le_mul_of_pos_left _ pl))
  have nd : n ≤ scale L R (4*d+4) := st.1
  have sb : S.card ≤ n := by simpa using card_le_univ S
  have group (i : ℕ) (hi : i ≤ d) (pos : 1 ≤ i) :
      ∃ B : Finset (Fin k), (∀ l ∈ B, mass b S {l} ≤ 2*amount L R d i) ∧
      2*(coefficient r*bulk L R d*amount L R d i) ≤ mass b S B := by
    obtain ⟨B,len,same⟩ := st.2.2 i hi pos
    have eq (l) (hl : l ∈ B \ G) : mass b univ {l} = 2*amount L R d i := by
      obtain ⟨m,u⟩ := mem_sdiff.mp hl
      have ne : l ≠ j := fun q => u (q.symm ▸ jg)
      rw [show b = mask c G j from rfl,mask_mass jg,if_neg ne,if_neg u,mt.2,same l m]
    refine ⟨B \ G,fun l a => (mass_mono (subset_univ S) Subset.rfl).trans_eq (eq l a),?_⟩
    have before : mass b univ (B \ G) = (B \ G).card*(2*amount L R d i) := by
      rw [mass_sum,sum_congr rfl eq,sum_const,smul_eq_mul]
    have num : (coefficient r+4)*bulk L R d ≤ (B \ G).card := by
      have l : L ≤ bulk L R d := Nat.le_mul_of_pos_right _ (by positivity : 0 < R^(4*d+2))
      have u := card_le_card (show B ∩ G ⊆ G from inter_subset_right)
      have := card_sdiff_add_card_inter B G
      rw [len] at this
      linarith only [this,u,size,l,show 0 ≤ bulk L R d from Nat.zero_le _]
    have price : (n-S.card)*n ≤ 4*(bulk L R d*amount L R d i) := by
      apply (Nat.mul_le_mul loss nd).trans
      rw [mul_assoc]
      apply Nat.mul_le_mul_left
      unfold widthAt bulk amount
      apply pairMono pr;omega
    have drop := mass_drop sym (B \ G) (subset_univ S)
    have a (v) (_ : v ∈ univ \ S) : (nbr b univ (B \ G) v).card ≤ n := by
      simpa using card_le_univ (nbr b univ (B \ G) v)
    have z := sum_le_sum a
    rw [sum_const,smul_eq_mul,card_sdiff (subset_univ S),card_univ,Fintype.card_fin] at z
    rw [before] at drop
    linarith only [z,price,drop,Nat.mul_le_mul_right (2*amount L R d i) num]
  choose! B small mu using group
  obtain ⟨v,g⟩ := oneRoot pd dr hroom pl pr (sb.trans nd) sym cap B small mu
  obtain ⟨a,t⟩ := unmask g
  refine ⟨v,a,?_⟩
  intro U W u f o
  obtain ⟨w,T,P,q,s,l⟩ := t U W u f o
  exact ⟨w,T,P,q,s,l.mono_right (union_subset_union (subset_insert ..) Subset.rfl)⟩

theorem reservoir (hk : 1 ≤ k) (dr : d ≤ r) (pd : 1 ≤ d) (pl : 1 ≤ L) (pr : 1 ≤ R)
    (hroom : h+1 ≤ budget r d) (st : Stock r d L R n e) (mt : Matches e c)
    (loss : n-S.card ≤ widthAt L R d) (few : F.card < L) :
    2*widthAt L R d < (roots c S F d h).card := by
  let X := roots c S F d h
  by_contra! low
  have sub : X ⊆ S := fun _ u => (mem_roots.mp u).1
  have sz : n-(S \ X).card ≤ 4*widthAt L R d := by
    rw [card_sdiff sub]
    change X.card ≤ _ at low
    omega
  obtain ⟨v,a,g⟩ := fromStock hk dr pd pl pr hroom st mt sz few
  exact (mem_sdiff.mp a).2 (mem_roots.mpr ⟨(mem_sdiff.mp a).1,freshUp sdiff_subset g⟩)

end Rainbow.Packing
