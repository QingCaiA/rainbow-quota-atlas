import Rainbow.Trim
import Rainbow.Widths

open Finset Filter
namespace Rainbow.Cascade
open Nested ChainRate
variable {k n r m : ℕ}

/-- The colouring, including the assignment of the given labels, is chosen
    before the target length above the cutoff. -/
theorem universal (hr : 2 ≤ r) (hk : 1 ≤ k)
    (hn : (16*(r:ℝ)+10)*(k:ℝ)^power r ≤ n)
    (e : Fin k → ℕ) (he : (∑ i, e i) = n.choose 2) :
    ∃ c : Fin n → Fin n → Fin k, Matches e c ∧
      ∀ m ≥ 2*r, ¬ Graph.Copy c (range (2*m+1)) (loose m) := by
  obtain ⟨R,w,h,size⟩ := chooseWidths r hk
  have fit : (8*r+5)*k*R ≤ n := by
    rw [mul_assoc]
    have t : (8*(r:ℝ)+5)*↑(k*R:ℕ) ≤ n := by
      linarith only [hn,mul_le_mul_of_nonneg_left size (by positivity : (0:ℝ) ≤ 8*r+5)]
    exact_mod_cast t
  obtain ⟨j,x,f,eq,pl,paid⟩ := allocate h hr hk fit e he
  have gap (i) : w i ≤ w (r+1) ∨ w (r+2) ≤ w i :=
    (le_or_gt i (r+1)).imp (fun l => h.mono l) (fun b => h.mono (by omega))
  obtain ⟨_,c,Y,a,p,q,sc,count,b,all,_⟩ := build j (h.mono (by omega)) gap pl
    (univ : Finset (Fin n)) (by simpa using eq)
  exact ⟨c,⟨sc,fun i => by rw [count,paid]⟩,fun _ hm => forbidden b h.mono hr all hm⟩

theorem upper (hr : 2 ≤ r) (hm : 2*r ≤ m) (hk : 1 ≤ k) :
    ∃ N : ℕ, IsLeast {a | Graph.Universal (range (2*m+1)) (loose m) k a} N ∧
      (N:ℝ) ≤ (16*(r:ℝ)+11)*(k:ℝ)^(1 + 1 / (2*(r:ℝ)+1)) := by
  classical
  let z := (16*(r:ℝ)+10)*(k:ℝ)^power r
  have g : Graph.Universal (range (2*m+1)) (loose m) k ⌈z⌉₊ := by
    intro n hn e he
    obtain ⟨c,p,b⟩ := universal hr hk ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn)) e he
    exact ⟨c,p.1,p.2,b _ hm⟩
  have ex : ∃ a, Graph.Universal (range (2*m+1)) (loose m) k a := ⟨_,g⟩
  refine ⟨Nat.find ex,Nat.isLeast_find ex,?_⟩
  have one : 1 ≤ (k:ℝ)^power r :=
    Real.one_le_rpow (by exact_mod_cast hk) (by unfold power;positivity)
  have h : (Nat.find ex : ℝ) ≤ ↑⌈z⌉₊ := Nat.cast_le.mpr (Nat.find_min' ex g)
  have t := Nat.ceil_lt_add_one (by unfold z;positivity : 0 ≤ z)
  change _ ≤ (16*(r:ℝ)+11)*(k:ℝ)^power r
  unfold z at h t
  linarith only [one,h,t]

theorem vanishing : Tendsto (fun r : ℕ => 1 / (2*(r:ℝ)+1)) atTop (nhds 0) := by
  have h : Tendsto (fun r : ℕ => 2*(r:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (f:=fun r : ℕ => (r:ℝ))
      (fun r => by linarith [Nat.cast_nonneg (α:=ℝ) r]) tendsto_natCast_atTop_atTop
  simpa only [one_div] using h.inv_tendsto_atTop

theorem eight (hk : 1 ≤ k) (hm : 8 ≤ m) :
    ∃ N, IsLeast {a | Graph.Universal (range (2*m+1)) (loose m) k a} N ∧ (N:ℝ) ≤ 75*(k:ℝ)^((10:ℝ)/9) := by
  have h := upper (by decide : 2 ≤ 4) hm hk
  norm_num at h
  exact h

theorem ten (hk : 1 ≤ k) (hm : 10 ≤ m) :
    ∃ N, IsLeast {a | Graph.Universal (range (2*m+1)) (loose m) k a} N ∧ (N:ℝ) ≤ 91*(k:ℝ)^((12:ℝ)/11) := by
  have h := upper (by decide : 2 ≤ 5) hm hk
  norm_num at h
  exact h

end Rainbow.Cascade
