import Rainbow.Rectangle105
import Rainbow.Tree105
import Rainbow.Mixed100

open Finset
namespace Rainbow.Stem
open Spectrum Profile PruneRank Ranks Substitution
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
    {G : ℕ → ℕ → Prop} {c : V → V → C} {S H Y : Finset V}
    {q r t L x : ℕ}

noncomputable def reserve (q : ℕ) := rounds q*(5*rounds q)+5

/-- The product of the two adjacent natural scales exactly matches the cap. -/
lemma balance (r x : ℕ) : (Substitution.scale r x)^2 = quota r x 0 * quota r x 1 := by
  unfold Substitution.scale quota
  rw [← pow_mul,← pow_add,show (2*r+3)*2=2*r+2+2*0+(2*r+2+2*1) by omega]

theorem entrance (hr : 2 ≤ r) (px : 1 ≤ x)
    (stock : Reservoirs c S r x L (reserve q)) :
    let H := EvenScale.centres c S r L
    let U := EvenScale.centres c S (r-1) L
    let Y := layer c (rounds q) U (rounds q)
    ∃ a ∈ H, ∃ b ∈ H, ∃ z ∈ Y, a ≠ b ∧ a ≠ z ∧ b ≠ z ∧ c a b ≠ c b z := by
  let h := rounds q
  let H := EvenScale.centres c S r L
  let U := EvenScale.centres c S (r-1) L
  let Y := layer c h U h
  have hs : H ⊆ S := fun _ e => (EvenScale.mem_centres.mp e).1
  have us : U ⊆ S := fun _ e => (EvenScale.mem_centres.mp e).1
  have ys : Y ⊆ S := (layer_sub ..).trans us
  have high := stock.2 0 (by omega)
  rw [Nat.sub_zero] at high
  have low := stock.2 1 (by omega)
  have hp : 3 ≤ h := by unfold h rounds;omega
  have loss := retained stock.1 us hp h
  have bound : Substitution.scale r x ≤ quota r x 1 := Nat.pow_le_pow_right px (by omega)
  have le : quota r x 0 ≤ quota r x 1 := Nat.pow_le_pow_right px (by omega)
  have pos : 0 < quota r x 0 := by unfold quota;positivity
  have big : 2*quota r x 0 ≤ H.card :=
    (Nat.mul_le_mul_right _ (show 2 ≤ reserve q by unfold reserve;omega)).trans high.le
  have wide : 2*quota r x 0 + quota r x 1 ≤ Y.card := by
    change (h*(5*h)+5)*quota r x 1 < U.card at low
    rw [add_mul] at low
    change U.card ≤ Y.card + h*(5*h*Substitution.scale r x) at loss
    rw [← mul_assoc] at loss
    have := Nat.mul_le_mul_left (h*(5*h)) bound
    omega
  exact crossing stock.1 hs ys big wide (by omega)
    (by rw [balance, mul_assoc]; have : 0 < quota r x 0 * quota r x 1 := Nat.mul_pos pos (pos.trans_le le)
        omega)

omit [DecidableEq V] [DecidableEq C] in
lemma headColours {f : ℕ → V} (sym : ∀ u v, c u v = c v u) (b : Handle q G t)
    (diff : t=2 → c (f 0) (f 1) ≠ c (f 1) (f 2)) :
    Colours c (range (t+1)) G f := by
  have step (u v) (hu : u ∈ range (t+1)) (hv : v ∈ range (t+1)) (e : G u v) :
      ((u=0 ∧ v=1 ∨ u=1 ∧ v=0) ∧ c (f u) (f v) = c (f 0) (f 1)) ∨
      ((u=1 ∧ v=2 ∨ u=2 ∧ v=1) ∧ t=2 ∧ c (f u) (f v) = c (f 1) (f 2)) := by
    have h := mem_range.mp hu
    have l := mem_range.mp hv
    have a := b.prefix u v (by omega) (by omega) e
    unfold line at a
    have := b.len
    rcases (show (u=0 ∧ v=1) ∨ (u=1 ∧ v=0) ∨ (u=1 ∧ v=2) ∨ (u=2 ∧ v=1) by omega) with
      ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .inl ⟨.inl ⟨rfl,rfl⟩,rfl⟩
    · exact .inl ⟨.inr ⟨rfl,rfl⟩,sym ..⟩
    · exact .inr ⟨.inl ⟨rfl,rfl⟩,by omega,rfl⟩
    exact .inr ⟨.inr ⟨rfl,rfl⟩,by omega,sym ..⟩
  intro u hu v hv e a ha d hd g eq
  rcases step u v hu hv e with ⟨p,m⟩|⟨p,l,m⟩ <;>
    rcases step a d ha hd g with ⟨s,n⟩|⟨s,k,n⟩
  · omega
  · exact (diff k (m.symm.trans (eq.trans n))).elim
  · exact (diff l (n.symm.trans (eq.symm.trans m))).elim
  omega

omit [DecidableEq C] in
theorem initial (sym : ∀ u v, c u v = c v u) (d : Handle q G t)
    (pick : ∃ a ∈ H, ∃ b ∈ H, ∃ z ∈ Y, a ≠ b ∧ a ≠ z ∧ b ≠ z ∧ c a b ≠ c b z) :
    Fit c H Y (range t) (range (t+1)) G := by
  obtain ⟨a,ha,b,hb,z,hz,ab,az,bz,ne⟩ := pick
  let f := fun i : ℕ => if i=t then z else if i=0 then a else b
  have len := d.len
  refine ⟨f,?_,?_,headColours sym d ?_⟩
  · intro i hi
    have := mem_range.mp hi
    simp only [mem_range,f]
    split_ifs <;> first | assumption | omega
  · intro i hi j hj eq
    have := mem_range.mp hi
    have := mem_range.mp hj
    unfold f at eq
    split_ifs at eq <;> first | omega | contradiction | exact (az eq.symm).elim | exact (ab eq.symm).elim | exact (bz eq.symm).elim
  rintro rfl
  simpa [f] using ne

end Rainbow.Stem
