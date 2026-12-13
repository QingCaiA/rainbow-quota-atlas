import Rainbow.Greedy
import Rainbow.Split
import Rainbow.Shields

open Finset
namespace Rainbow.Packing
open Long Cuts Cascade
variable {n k x r m a : ℕ} {link : Bool} {e : Fin k → ℕ}

lemma positive (link : Bool) (r : ℕ) : 1 ≤ exponent link r := by
  unfold exponent
  split <;> omega

lemma basePrice (xp : 1 ≤ x) (hk : 1 ≤ k) (tm : 1 ≤ m)
    (fit : 8*k*x ≤ n) (enough : k ≤ m*x^(a+2)) (he : (∑ i,e i) = n.choose 2) :
    ∃ F : Finset (Fin k), F.card ≤ m ∧ ∃ j ∈ F, 4*k^2 ≤ pool e F j j*x^a := by
  obtain ⟨F,sz,large⟩ := select e (min_le_right m k)
  have p : 0 < min m k := lt_min tm hk
  obtain ⟨j,inF⟩ := card_pos.mp (p.trans_eq sz.symm)
  refine ⟨F,sz.trans_le (min_le_left ..),j,inF,?_⟩
  have room : k ≤ min m k*x^(a+2) := by
    rcases le_total m k with h|h
    · rwa [min_eq_left h]
    rw [min_eq_right h];exact Nat.le_mul_of_pos_right _ (by positivity)
  have money : 4*k^2*x^2 ≤ n.choose 2 := by
    have np : 2 ≤ n := by have := Nat.mul_pos hk xp;linarith only [this,fit]
    change _ ≤ edges n
    linarith only [twice n,Nat.mul_le_mul_left n np,Nat.pow_le_pow_left fit 2,
      Nat.zero_le ((k*x)^2)]
  rw [he] at large
  have h := (Nat.mul_le_mul_left (min m k) money).trans large
  apply le_of_mul_le_mul_left _ (show 0 < k*x^2 by positivity)
  rw [pool,if_pos rfl]
  rw [pow_add] at room
  linarith only [Nat.mul_le_mul_left (4*k^2*x^2) room,Nat.mul_le_mul_right (x^a*x^2) h]

/-- The covering palette is allowed to depend on the requested join and depth. -/
theorem upperCover (hr : 2 ≤ r) (xp : 1 ≤ x) (small : x^r ≤ k)
    (hn : (8*r+12)*k*x ≤ n) (tm : 1 ≤ m) (enough : k ≤ m*x^exponent link r)
    (e : Fin k → ℕ) (he : (∑ i,e i) = n.choose 2) :
    ∃ c : Fin n → Fin n → Fin k, Matches e c ∧ Stops r link m c := by
  let a := exponent link r-2
  have eq : exponent link r = a+2 := by unfold a exponent;split <;> omega
  have hk : 1 ≤ k := (show 0 < x^r by positivity).trans_le small
  have fit : 8*k*x ≤ n := (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right k
    (show 8 ≤ 8*r+12 by omega))).trans hn
  rw [eq] at enough
  obtain ⟨F,sz,j,inF,pay⟩ := basePrice xp hk tm fit enough he
  have sum := (poolSize e inF).trans he
  have main : ∃ c : Fin n → Fin n → Fin k, Matches (pool e F j) c ∧
      ∀ T P, Piece c univ r link T P → j ∈ P := by
    cases link with
    | true =>
      rw [show a = 2*r by simp [a,exponent]] at pay
      exact square (by omega) xp small hn _ sum j pay
    | false =>
      rw [show a = 2*r-1 by simp [a,exponent]] at pay
      obtain ⟨c,matchC,avoid⟩ := atPeak hr xp small hn _ sum j pay
      refine ⟨c,matchC,?_⟩
      intro T P p
      cases p with
      | one q =>
        obtain ⟨_,_,g⟩ := q.run matchC.1
        exact (avoid _ le_rfl (copy matchC.1 g le_rfl).copy).elim
  obtain ⟨_,matchC,h⟩ := main
  obtain ⟨c,mt,B,b,z⟩ := poolCover inF matchC h
  exact ⟨c,mt,B,b.trans sz,z⟩

end Rainbow.Packing
