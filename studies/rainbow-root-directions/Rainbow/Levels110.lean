import Rainbow.Pressure110
open Finset
namespace Rainbow.Directions
open Long Packing
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S X Y : Finset V} {B : Finset C} {c : V → V → C}
  {q d H L R i : ℕ}

lemma expense (pd : 1 ≤ d) (dh : d ≤ H) (pl : 1 ≤ L) (pr : 1 ≤ R)
    (wide : radius H q ≤ R) (w : Rich c S H d L R)
    (prior : 2 ≤ d → 3*amount L R d 1 < (pool c S ∅ q (d-1)).card)
    (pi : 1 ≤ i) (small : ∀ l ∈ B, mass c S {l} ≤ 2*amount L R d i) :
    let X := roots c S ∅ d q
    let D := pool c S ∅ q d
    (∑ v ∈ X \ D, (nbr c S B v).card) ≤ bulk L R d * amount L R d i := by
  let X := roots c S ∅ d q
  let D := pool c S ∅ q d
  let T := X \ D
  have xs : X ⊆ S := fun _ h => (mem_roots.mp h).1
  have ts : T ⊆ S := sdiff_subset.trans xs
  have fresh (v) (hv : v ∈ T) := (mem_roots.mp (mem_sdiff.mp hv).1).2
  have no (v) (hv : v ∈ T) (good : Tower c S ∅ q d v) :=
    (mem_sdiff.mp hv).2 (member.mpr ⟨ts hv,good⟩)
  rcases pd.eq_or_lt with e|two
  · subst d
    have empty : T = ∅ := Finset.eq_empty_of_forall_not_mem fun v hv =>
      no v hv (by rw [towerStep];exact ⟨ts hv,fresh _ hv,by omega⟩)
    change (∑ v ∈ T, _) ≤ _
    simp [empty]
  let Y := pool c S ∅ q (d-1)
  have ys : Y ⊆ S := fun _ h => (member.mp h).1
  obtain ⟨short,ql⟩ := sparse dh pl pr wide
  have cap : Caps c S ∅ (side L R d) (peak L R d) :=
    ⟨w.2.1,Nat.mul_pos pl (pow_pos pr _),(product L R d).2.1.le,w.2.2.1,by simp⟩
  obtain ⟨Z,sub,sz,tower⟩ := prune cap ts fresh
  have zo : Z = ∅ := Finset.eq_empty_of_forall_not_mem fun v hv => no v (sub hv) (tower _ hv)
  rw [zo,card_empty,zero_add] at sz
  have big : 2*amount L R d 1+q+1 < Y.card := by
    have le := ql.trans (amountLe pr d (show 0 ≤ 1 by omega))
    have g := prior two
    unfold Y;omega
  have room : 4*q ≤ R := by
    unfold radius at wide
    linarith only [wide,Nat.zero_le (H*(q+1)),Nat.zero_le q]
  apply badCost two pl pr w.1 w.2.1 w.2.2.1 pi small ts (sz.trans short) ys _ room
  intro v hv g
  have h := hopOf ys big (P:=Tower c S ∅ q (d-1)) (fun _ y => (member.mp y).2) g
  apply no v hv
  have f := fresh v hv
  rw [show d=d-1+1 by omega,towerStep]
  exact ⟨ts hv,by rwa [Nat.sub_add_cancel pd],fun _ => h⟩

set_option maxHeartbeats 1200000 in
theorem levels (pd : 1 ≤ d) (dh : d ≤ H) (pl : 1 ≤ L) (pr : 1 ≤ R)
    (wide : radius H q ≤ R) (room : q ≤ budget H d) (w : Rich c S H d L R) :
    3*widthAt L R d < (pool c S ∅ q d).card := by
  induction d generalizing L with
  | zero => omega
  | succ l ih =>
    have prior (two : 2 ≤ l+1) :
        3*amount L R (l+1) 1 < (pool c S ∅ q (l+1-1)).card := by
      obtain ⟨h,eq⟩ := down pr w
      rw [← eq]
      exact ih (by omega) (by omega) (Nat.mul_pos pl (pow_pos pr _)) (by unfold budget at *;omega) h
    let d := l+1
    let X := roots c S ∅ d q
    let D := pool c S ∅ q d
    by_contra! few
    have work (i : ℕ) (id : i ≤ d) (pi : 1 ≤ i) :
        ∃ B : Finset C, (∀ j ∈ B, mass c (S \ X) {j} ≤ 2*amount L R d i) ∧
          2*(coefficient H*bulk L R d*amount L R d i) ≤ mass c (S \ X) B := by
      obtain ⟨B,small,mu⟩ := w.2.2.2 i id pi
      refine ⟨B,fun j m => (mass_mono sdiff_subset Subset.rfl).trans (small j m),?_⟩
      have e := expense pd dh pl pr wide w prior pi small
      have drop := dropCost (S:=S) w.2.1 X D B
      have price : D.card*S.card ≤ 3*(bulk L R d*amount L R d i) := by
        apply (Nat.mul_le_mul few w.1).trans
        rw [mul_assoc]
        apply Nat.mul_le_mul_left
        unfold widthAt bulk amount d
        apply pairMono pr;omega
      change (∑ v ∈ X \ D, (nbr c S B v).card) ≤ bulk L R d*amount L R d i at e
      change 2*((coefficient H+4)*bulk L R d*amount L R d i) ≤ mass c S B at mu
      linarith only [mu,price,e,drop]
    choose! B small mu using work
    obtain ⟨v,g⟩ := oneRoot pd dh room pl pr ((card_le_card (show S \ X ⊆ S from sdiff_subset)).trans w.1)
      w.2.1 (fun j => (mass_mono sdiff_subset Subset.rfl).trans (w.2.2.1 j)) B small mu
    have ready := ordinary.mpr g
    obtain ⟨_,_,_,r,_⟩ := g ∅ ∅ (by simp) (by simp) (by simp)
    obtain ⟨s,out⟩ := mem_sdiff.mp (r.sub r.ends.1)
    exact out (mem_roots.mpr ⟨s,freshUp sdiff_subset ready⟩)

end Rainbow.Directions
