import Rainbow.Words111

/-! Same number and lengths of arms, same positions of paired full
arms. Relocating a single full arm switches the exponent. -/
open Finset Filter
namespace Rainbow.ArmClosure
open Spectrum Profile Ranks
open Substitution (Exact HasPower power)
variable {q r i j : ℕ}

noncomputable def seed (q r : ℕ) : Profile :=
  ⟨q,2*q,fun a => a/2,fun a => if a < 2 then r else 1,
    by intro a h;change a/2 < q;omega⟩

lemma seedOK (hq : 3 ≤ q) (hr : 2 ≤ r) : Input (seed q r) r := by
  constructor
  · intro v hv
    change v < q at hv
    refine ⟨2*v,show 2*v < 2*q by omega,2*v+1,show 2*v+1 < 2*q by omega,by omega,
      show 2*v/2=v by omega,show (2*v+1)/2=v by omega,?_,?_⟩ <;>
      simp only [seed] <;> split <;> omega
  · intro a _
    simp only [seed];split <;> omega
  simp only [seed]
  exact ⟨0,by omega,1,by omega,by omega,rfl,by simp,by simp⟩

lemma quiet (q) (hr : 2 ≤ r) : ¬Far (seed q r) r := by
  simp only [Far,seed]
  rintro ⟨a,_,e,h⟩
  split at h <;> omega

noncomputable def move (r : ℕ) (hi : i < q) := add (seed q r) i r hi

lemma pairs (hr : 2 ≤ r) (hi : i < q) (j) : (move r hi).Twin r j ↔ j=0 := by
  simp only [Twin,move,add,seed]
  constructor
  · rintro ⟨a,ha,b,hb,ne,p,t,l,m⟩
    split_ifs at p t l m <;> omega
  rintro rfl
  exact ⟨0,by omega,1,by omega,by omega,by simp [show 0 < 2*q by omega],by simp [show 1 < 2*q by omega],
    by simp [show 0 < 2*q by omega],by simp [show 1 < 2*q by omega]⟩

lemma singleWord (r) (hi : i < q) : Apply r (seed q r) [(i,r)] (move r hi) :=
  .cons (P:=seed q r) hi le_rfl (.nil _)

noncomputable def cost (r : ℕ) (hi : i < q) (G : ℕ → ℕ → Prop) (k : ℕ) :=
  start (move r hi).vertices ((move r hi).Edge G) k

theorem counter (hr : 2 ≤ r) {G : ℕ → ℕ → Prop} (d : Stem.Handle q G 2)
    (nearby : i ≤ 1) (remote : 2 ≤ j) (hi : i < q) (hj : j < q) :
    (move r hi).len = (move r hj).len ∧ (move r hi).m = (move r hj).m ∧
    (∀ v, (move r hi).Twin r v ↔ (move r hj).Twin r v) ∧
    Exact (move r hi).vertices ((move r hi).Edge G) (2*r+1) ∧
    Exact (move r hj).vertices ((move r hj).Edge G) (2*r+2) ∧
    Tendsto (fun k => (cost r hj G k:ℝ)/cost r hi G k) atTop (nhds 0) := by
  have h := seedOK d.room hr
  have u := (singleWord r hi).fold h
  have v := (singleWord r hj).fold h
  have no : ¬ Far (move r hi) r := by
    rw [u.2.2]
    have z : ¬Hit r [(i,r)] := by simp [Hit,show ¬2 ≤ i by omega]
    exact not_or.mpr ⟨quiet q hr,z⟩
  have yes := v.2.2.mpr (.inr ⟨j,by simp,remote⟩)
  have a := near hr (G:=G) (P:=move r hi) d u.2.1 no
  have b := far hr (G:=G) (P:=move r hj) d v.2.1 yes
  exact ⟨rfl,rfl,fun t => (pairs hr hi t).trans (pairs hr hj t).symm,a,b,
    a.ratio b (by omega) (by omega)⟩

lemma lineHandle (hq : 3 ≤ q) : Stem.Handle q line 2 := by
  refine ⟨⟨line_sym,line_loop,?_,?_⟩,.inr rfl,hq,?_,?_⟩
  · intro i hp _
    exact ⟨i-1,by omega,.inr (by omega)⟩
  · unfold line;intros;omega
  · unfold line;intros;omega
  unfold line;intros;omega

theorem test (hr : 2 ≤ r) :
    (∀ v, (move r (show 1 < 3 by decide)).Twin r v ↔
      (move r (show 2 < 3 by decide)).Twin r v) ∧
    Tendsto (fun k => (cost r (show 2 < 3 by decide) line k:ℝ) /
      cost r (show 1 < 3 by decide) line k) atTop (nhds 0) := by
  have t := counter hr (lineHandle (show 3 ≤ 3 by decide)) (i:=1) (j:=2) le_rfl le_rfl
    (by decide) (by decide)
  exact ⟨t.2.2.1,t.2.2.2.2.2⟩

end Rainbow.ArmClosure
