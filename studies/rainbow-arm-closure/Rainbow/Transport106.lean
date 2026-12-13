import Rainbow.Extract106

open Finset
namespace Rainbow.Crossing
open Long (Supply)
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {c : V → V → C} {S T U : Finset V} {B : Finset C}
  {K J b A L r m R h W M : ℕ}

noncomputable def rate (m L : ℕ) := Ranks.width L+price m+1
noncomputable def multiplier (m R h W : ℕ) := (2001+R+loss m+h)*W
noncomputable def weight (m L R : ℕ) :=
  1000*multiplier m R (height m+4) (rate m L)+2*R

omit [DecidableEq V] [DecidableEq C] in
lemma costs (pw : 1 ≤ W) (bp : 1 ≤ b) (bk : b ≤ K) (jk : J ≤ K)
    (scale : S.card*A ≤ K*K*b) (eq : M=multiplier m R h W) :
    1 ≤ M*K*b ∧ b ≤ W*b ∧ (h+1)*(b*(W*b)) ≤ M*K*b ∧
    S.card*(1000*(2*A)*(W*b)) ≤ (M*K*b)*(M*K*b) ∧
    (R*J+loss m*b)*(W*b) ≤ M*K*b := by
  have kp := bp.trans bk
  have mp : 1 ≤ M := by rw [eq];unfold multiplier;exact Nat.mul_pos (by omega) pw
  have x : (h+1)*W ≤ M := by rw [eq];apply Nat.mul_le_mul_right;omega
  have y : (R+loss m)*W ≤ M := by rw [eq];apply Nat.mul_le_mul_right;omega
  have t : 2000*W ≤ M := by rw [eq];apply Nat.mul_le_mul_right;omega
  refine ⟨Nat.mul_pos (Nat.mul_pos mp kp) bp,Nat.le_mul_of_pos_left _ pw,?_,?_,?_⟩
  · linarith only [Nat.mul_le_mul_right b (Nat.mul_le_mul x bk)]
  · have cost := Nat.mul_le_mul (scale) (Nat.mul_le_mul_right b
      (t.trans (Nat.le_mul_of_pos_left M mp)))
    linarith only [cost]
  have l : R*J+loss m*b ≤ (R+loss m)*K := by
    rw [add_mul];exact Nat.add_le_add (Nat.mul_le_mul_left _ jk) (Nat.mul_le_mul_left _ bk)
  linarith only [Nat.mul_le_mul_right (W*b) l,Nat.mul_le_mul_right (K*b) y]

def Pool (c : V → V → C) (S U : Finset V) (m Z : ℕ) :=
  ∃ Y ⊆ U, Z < Y.card ∧ ∀ v ∈ Y, ∀ w ∈ Y, v ≠ w → Channel c S 5 m v w

set_option maxHeartbeats 1400000 in
theorem transport (cap : Caps c S B b A) (hr : 1 ≤ r) (hm : 3 ≤ m)
    (ts : T ⊆ S) (tu : T ⊆ U) (us : U ⊆ S)
    (high : ∀ v ∈ T, Supply c S v r (L+6)) (weak : ∀ v ∈ S, Supply c S v r L → v ∈ U)
    (bk : b ≤ K) (jk : J ≤ K) (scale : S.card*A ≤ K*K*b) (cheap : J*S.card ≤ K*b)
    (volume' : weight m L R*K*b < ∑ v ∈ T, (nbr c S B v).card) :
    Pool c S U m (R*J) := by
  let W := rate m L
  let h := height m+4
  let M := multiplier m R h W
  let Y := U.filter fun v => W*b < (nbr c S B v).card
  have ys : Y ⊆ U := filter_subset _ _
  by_cases big : R*J < Y.card
  · refine ⟨Y,ys,big,?_⟩
    intro v hv w hw ne
    have wide (i) (hi : i ∈ Y) : price m*b < (nbr c S B i).card :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (by unfold W rate;omega)) (mem_filter.mp hi).2
    intro D F u f out left l lo hi
    exact openings cap hm (us (ys hv)) (us (ys hw)) ne (wide _ hv) (wide _ hw)
      D F u f out left l (by omega) hi
  have small : Y.card ≤ R*J := le_of_not_gt big
  have q : 1000*(M*K*b)+2*(Y.card*S.card) ≤ (edges c S B T).card := by
    rw [volume]
    change (1000*M+2*R)*K*b < _ at volume'
    linarith only [volume',Nat.mul_le_mul_right S.card small,Nat.mul_le_mul_left R cheap]
  obtain ⟨E,es,n,away⟩ := remove ts (ys.trans us) q
  obtain ⟨sub,roots,left,right⟩ := balanced cap hr ts tu high weak
    (d:=W*b) (Nat.mul_le_mul_right _ (by unfold W rate;omega))
    (fun _ i d => mem_filter.mpr ⟨i,d⟩) es away
  obtain ⟨np,db,bd,reg,enough⟩ := costs (show 1 ≤ W by unfold W rate;omega) cap.pos bk jk
    scale (show M=multiplier m R h W from rfl)
  have s : Sample c S T B E b A (W*b) (M*K*b) h := ⟨cap,sub,roots,left,right,n,np,db,bd,reg⟩
  obtain ⟨Z,z,t,g⟩ := s.long ts (m:=m) le_rfl enough
  exact ⟨Z,z.trans tu,t,g⟩

end Rainbow.Crossing
