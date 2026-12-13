import Rainbow.Layout111
import Rainbow.Supports111

open Finset Filter
namespace Rainbow.ArmClosure
open Ranks PruneRank Spectrum Profile Crossing
open Substitution (Exact HasPower exactOf)
variable {W : Type*} {X : Finset W} {H : W → W → Prop}
    {P : Profile} {G : ℕ → ℕ → Prop} {r k i j a : ℕ} {D E : Finset ℕ}

def Upper (X : Finset W) (H : W → W → Prop) (d : ℕ) (C : ℝ) :=
  ∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, Start X H k N ∧ (N:ℝ) ≤ C*(k:ℝ)^Substitution.power d

lemma ofDeny {d : ℕ} {C : ℝ} (pos : 0 ≤ C)
    (avoid : ∀ k : ℕ, 1 ≤ k → ∀ n : ℕ, C*(k:ℝ)^Substitution.power d ≤ n → Deny X H n k) :
    Upper X H d (C+1) := by
  classical
  intro k hk
  let z := C*(k:ℝ)^Substitution.power d
  have h : Graph.Universal X H k ⌈z⌉₊ := by
    intro n hn e he
    obtain ⟨c,b,u⟩ := avoid _ hk n ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn)) e he
    exact ⟨c,b.1,b.2,u⟩
  have ex : ∃ a, Graph.Universal X H k a := ⟨_,h⟩
  refine ⟨Nat.find ex,Nat.isLeast_find ex,?_⟩
  have one : 1 ≤ (k:ℝ)^Substitution.power d :=
    Real.one_le_rpow (by exact_mod_cast hk) (by unfold Substitution.power;positivity)
  have a : (Nat.find ex : ℝ) ≤ ↑⌈z⌉₊ := Nat.cast_le.mpr (Nat.find_min' ex h)
  have t := Nat.ceil_lt_add_one (by unfold z;positivity : 0 ≤ z)
  unfold z at a t
  linarith only [one,a,t]

theorem oddUpper (hr : 2 ≤ r) (sym : ∀ a b, H a b → H b a) (loop : ∀ a, ¬ H a a)
    (obs : Obstruction X H (r-2) False) : Upper X H (2*r+1) (16*(r:ℝ)+11) := by
  have a := ofDeny (X:=X) (H:=H) (d:=2*r+1) (C:=16*(r:ℝ)+10) (by positivity) (by
    intro k hk n hn
    apply oddDeny hr sym loop obs hk
    simpa only [Cascade.power,Substitution.power,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using hn)
  rwa [show 16*(r:ℝ)+10+1=16*r+11 by ring] at a

theorem evenUpper (hr : 1 ≤ r) (sym : ∀ a b, H a b → H b a) (loop : ∀ a, ¬ H a a)
    (obs : Obstruction X H (r-1) True) : Upper X H (2*r+2) (16*(r:ℝ)+19) := by
  have a := ofDeny (X:=X) (H:=H) (d:=2*r+2) (C:=16*(r:ℝ)+18) (by positivity) (by
    intro k hk n hn
    apply evenDeny hr sym loop obs hk
    simpa only [Spectrum.exponent,Substitution.power,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using hn)
  rwa [show 16*(r:ℝ)+18+1=16*r+19 by ring] at a

def Active (P : Profile) (r i : ℕ) := P.Twin 1 i ∧ LongAt P r i

def Link (P : Profile) (G : ℕ → ℕ → Prop) (r : ℕ) :=
  ∃ i < P.q, ∃ j < P.q, G i j ∧ Active P r i ∧ Active P r j

lemma jointGuard (hr : 2 ≤ r) (s : ∀ i j, G i j → G j i)
    (hi : i < P.q) (hj : j < P.q) (e : G i j) (b : P.Twin 1 i)
    (ha : a < P.m) (pa : P.parent a = i) (la : r ≤ P.len a) (t : Active P r j) :
    Guard P.vertices (P.Edge G) (r-2) (base i) (a,2) := by
  have first := (firstTriangle (G:=G) ha pa (by omega)).2.2.2.1
  refine ⟨first,P.symm s _ _ first,?_,outward ha pa (by omega)⟩
  refine .pass (y:=base j) (b.hub le_rfl) (by simp [base]) (edge_base hi hj e) ?_
  obtain ⟨p,x,hx,f,u⟩ := t
  exact fromArm p ⟨x,hx,f,by omega⟩ _

theorem adjacent (hr : 2 ≤ r) (s : ∀ i j, G i j → G j i) (l : ∀ i, ¬G i i)
    (h : Link P G r) : Obstruction P.vertices (P.Edge G) (r-2) False := by
  obtain ⟨i,hi,j,hj,e,m,n⟩ := h
  obtain ⟨a,ha,pa,la⟩ := m.2
  obtain ⟨b,hb,pb,lb⟩ := n.2
  refine ⟨_,_,_,_,jointGuard hr s hi hj e m.1 ha pa la n,
    jointGuard hr s hj hi (s _ _ e) n.1 hb pb lb m,
    .inr ⟨_,firstTriangle ha pa (by omega)⟩,.inr ⟨_,firstTriangle hb pb (by omega)⟩,?_⟩
  have ne : i ≠ j := fun u => l j (u ▸ e)
  simp [base,ne]

def Trigger (P : Profile) (G : ℕ → ℕ → Prop) (r : ℕ) :=
  (∃ i, P.Twin r i) ∨ Link P G r ∨ Obstruction P.vertices (P.Edge G) (r-2) False

theorem upperOdd (hr : 2 ≤ r) (s : ∀ i j, G i j → G j i) (l : ∀ i, ¬G i i)
    (h : Trigger P G r) : Upper P.vertices (P.Edge G) (2*r+1) (16*(r:ℝ)+11) := by
  rcases h with ⟨_,top⟩|h
  · intro k hk
    simpa only [Start,Substitution.power,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using
      PruneRank.upper hr (P.loop l) (odd_conflict hr top) hk
  exact oddUpper hr (P.symm s) (P.loop l) (h.elim (adjacent hr s l) id)

end Rainbow.ArmClosure
