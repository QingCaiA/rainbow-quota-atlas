import Rainbow.Pieces
import Rainbow.Grid

open Finset
namespace Rainbow.Packing
open Long
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {b : V → V → C} {v : V} {U T Y : Finset V} {P : Finset C}
  {n k r d L R m : ℕ} {link : Bool}
  {e : Fin k → ℕ} {c : Fin n → Fin n → Fin k}
  {S : Finset (Fin n)} {F : Finset (Fin k)}

lemma Twin.expand (a : Twin b U d v T P) (s : U ⊆ Y) : T ⊆ U ∧ Twin b Y d v T P := by
  obtain ⟨x,y,A,B,I,J,g,h,l,t,rfl,rfl⟩ := a
  exact ⟨union_subset g.sub h.sub,x,y,A,B,I,J,transfer g s (fun _ _ _ => rfl),
    transfer h s (fun _ _ _ => rfl),l,t,rfl,rfl⟩

lemma Piece.expand (a : Piece b U d link T P) (s : U ⊆ Y) : T ⊆ U ∧ Piece b Y d link T P := by
  cases a with
  | one g => exact ⟨(g.expand s).1,.one (g.expand s).2⟩
  | two g h l t p q =>
    exact ⟨union_subset (g.expand s).1 (h.expand s).1,
      .two (g.expand s).2 (h.expand s).2 l t p q⟩

/-- Only the mass of the common blacklist on pairs inside X matters. -/
lemma survivingEdge (c : V → V → C) (U : Finset V) (G : Finset C)
    (small : mass c U G < U.card*(U.card-1)) :
    ∃ v ∈ U, ∃ w ∈ U, v ≠ w ∧ c v w ∉ G := by
  by_contra! no
  have sub : U.offDiag ⊆ pairs c U G := by
    rintro ⟨v,w⟩ h
    obtain ⟨a,b,e⟩ := mem_offDiag.mp h
    exact mem_pairs.mpr ⟨a,b,e,no _ a _ b e⟩
  have y := card_le_card sub
  rw [offDiag_card] at y
  exact (not_lt_of_ge (by simpa only [mass,Nat.mul_sub,mul_one] using y)) small

noncomputable def surcharge (link : Bool) (R : ℕ) := if link then R^2 else 1
noncomputable def exponent (link : Bool) (d : ℕ) := if link then 2*d+2 else 2*d+1

theorem findPiece (hk : 1 ≤ k) (pd : 1 ≤ d) (dr : d ≤ r) (pl : 1 ≤ L) (pr : 1 ≤ R)
    (stock : Stock r d L R n e) (mt : Matches e c)
    (loss : n-S.card ≤ widthAt L R d) (few : F.card*surcharge link R < L) :
    ∃ T P, Piece c S d link T P ∧ Disjoint P F := by
  let h := 9*d+4
  have fee : 1 ≤ surcharge link R := show 0 < _ from by unfold surcharge;split <;> positivity
  have big := reservoir (h:=h) hk dr pd pl pr (by unfold h budget;omega) stock mt loss
    ((Nat.le_mul_of_pos_right _ fee).trans_lt few)
  let X := roots c S F d h
  cases link with
  | false =>
    obtain ⟨v,hv⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) big)
    obtain ⟨T,P,q,_,a⟩ := twinAt (mem_roots.mp hv).2 (U:=∅) (G:=∅)
      (by simp;unfold h;omega) (by simp;unfold h;omega) (by simp)
    exact ⟨T,P,.one q,by simpa using a⟩
  | true =>
    let s := widthAt L R d
    have sq : L*ceilingAt L R d = s*s*R^2 := by
      unfold s widthAt amount ceilingAt bulk scale
      rw [show 2*d+2+2*0=2*d+2 by omega]
      have f : R^(4*d+2)*R^4 = R^(2*d+2)*R^(2*d+2)*R^2 := by
        rw [← pow_add,← pow_add,← pow_add,show 4*d+2+4=2*d+2+(2*d+2)+2 by omega]
      linarith only [congrArg (L^2*·) f]
    have bound : F.card*ceilingAt L R d < s*s := by
      apply lt_of_mul_lt_mul_right _ (show 0 ≤ R^2 from Nat.zero_le _)
      rw [← sq]
      change F.card*R^2 < L at few
      rw [mul_right_comm]
      exact Nat.mul_lt_mul_of_pos_right few (by unfold ceilingAt bulk scale;positivity)
    have le : mass c X F < X.card*(X.card-1) := by
      apply ((mass_mono (subset_univ X) Subset.rfl).trans (capMass mt stock.2.1 F)).trans_lt
      change 2*s < X.card at big
      apply (Nat.mul_lt_mul_of_pos_left bound (by decide : 0 < 2)).trans_le
      rw [← mul_assoc]
      exact Nat.mul_le_mul (by omega) (by omega)
    obtain ⟨v,hv,w,hw,ne,u⟩ := survivingEdge c X F le
    exact glue (mem_roots.mp hv).2 (mem_roots.mp hw).2 le_rfl ne u

/-- The packing is allowed to be chosen after the two external bans. -/
theorem greedy (hk : 1 ≤ k) (pd : 1 ≤ d) (dr : d ≤ r) (pl : 1 ≤ L) (pr : 1 ≤ R)
    (stock : Stock r d L R n e) (mt : Matches e c)
    (loss : n-S.card + 12*(d+1)*m ≤ widthAt L R d)
    (few : (F.card + 12*(d+1)*m)*surcharge link R ≤ L) :
    ∃ T P, Pack c S d link m T P ∧ Disjoint P F := by
  induction m with
  | zero => exact ⟨∅,∅,.empty,disjoint_empty_left _⟩
  | succ m ih =>
    rw [Nat.mul_succ] at loss few
    obtain ⟨T,P,g,dis⟩ := ih (by omega)
      ((Nat.mul_le_mul_right _ (by omega : F.card+12*(d+1)*m ≤ F.card+(12*(d+1)*m+12*(d+1)))).trans few)
    have sz := g.size
    have z : n-(S \ T).card ≤ widthAt L R d := by
      have a := card_le_card (show S ∩ T ⊆ T from inter_subset_right)
      have b := card_sdiff_add_card_inter S T
      omega
    have l : (F ∪ P).card*surcharge link R < L := by
      apply lt_of_lt_of_le _ few
      have := card_union_le F P
      exact Nat.mul_lt_mul_of_pos_right (by omega)
        (show 0 < surcharge link R by unfold surcharge;split <;> positivity)
    obtain ⟨Y,Q,p,u⟩ := findPiece hk pd dr pl pr stock mt z l
    obtain ⟨sub,t⟩ := p.expand sdiff_subset
    have a := disjoint_union_right.mp u
    exact ⟨_,_,.add g t (disjoint_left.mpr fun _ i j => (mem_sdiff.mp (sub j)).2 i)
      a.2.symm,disjoint_union_left.mpr ⟨dis,a.1⟩⟩

end Rainbow.Packing
