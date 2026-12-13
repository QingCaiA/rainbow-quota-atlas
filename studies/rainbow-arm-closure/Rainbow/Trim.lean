import Rainbow.Layers
import Rainbow.Separation

open Finset
namespace Rainbow.Cascade
open Nested Long ChainRate
variable {V C : Type*} {Y : Finset V} {c : V → V → C}
  {j i : C} {p q : V → C} {m k n r d : ℕ} {a : V → ℕ} {w : ℕ → ℕ} {x y : V}

lemma Live.charge (h : Live w (w (r+2)) a j q x y i) (mono : Monotone w)
    (lo : r+2 ≤ d) (hx : w d ≤ a x)
    (hy : a y < w (d+1)) : i = q x := by
  have high := (mono lo).trans hx
  rcases h with ⟨l,_,_⟩|⟨u,l,g,_⟩|⟨_,_,_,e⟩
  · omega
  · have : d < u := lt_of_not_ge (fun ud => (not_lt_of_ge (mono ud)) (hx.trans_lt l))
    have := mono (show d+1 ≤ u by omega)
    omega
  rw [if_neg (not_lt.mpr high)] at e
  exact e

lemma Live.locked (h : Live w (w (r+2)) a j q x y i)
    (hx : a x < w (r+2)) (hy : a y < w (r+2)) : i = j := by
  rcases h with ⟨_,_,e⟩|⟨_,_,_,e⟩|⟨_,_,_,e⟩
  · exact e
  · rwa [if_pos hy] at e
  rwa [if_pos hx] at e

set_option maxHeartbeats 1000000 in
theorem forbidden [Fintype V] (h : Bands c univ Y w (w (r+2)) a j q p)
    (mono : Monotone w) (hr : 2 ≤ r) (all : ∀ y ∈ Y, a y < w (2*r)) (hm : 2*r ≤ m) :
    ¬ Graph.Copy c (range (2*m+1)) (loose m) := by
  rintro ⟨f,hf,rain⟩
  have mem (a : ℕ) (u : a ≤ 2*m) : a ∈ range (2*m+1) := mem_range.mpr (by omega)
  have diff {a b d e : ℕ} (aa : a ≤ 2*m) (bb : b ≤ 2*m) (dd : d ≤ 2*m) (ee : e ≤ 2*m)
      (ab : loose m a b) (de : loose m d e) (ne : (a≠d ∨ b≠e) ∧ (a≠e ∨ b≠d)) :
      c (f a) (f b) ≠ c (f d) (f e) := by
    intro eq
    rcases rain _ (mem _ aa) _ (mem _ bb) ab _ (mem _ dd) _ (mem _ ee) de eq with r|r <;> omega
  have tri (i a b d : ℕ) (hi : i < m) (ha : 2*i ≤ a ∧ a ≤ 2*i+2)
      (hb : 2*i ≤ b ∧ b ≤ 2*i+2) (hd : 2*i ≤ d ∧ d ≤ 2*i+2)
      (ne : a≠b ∧ a≠d ∧ b≠d) : Blade c univ (f a) (f b,f d) := by
    have ab : loose m a b := ⟨ne.1,i,by omega,ha.1,ha.2,hb⟩
    have ad : loose m a d := ⟨ne.2.1,i,by omega,ha.1,ha.2,hd⟩
    have bd : loose m b d := ⟨ne.2.2,i,by omega,hb.1,hb.2,hd⟩
    refine ⟨mem_univ _,mem_univ _,fun e => ne.1 (hf (mem _ (by omega)) (mem _ (by omega)) e),
      fun e => ne.2.1 (hf (mem _ (by omega)) (mem _ (by omega)) e),
      fun e => ne.2.2 (hf (mem _ (by omega)) (mem _ (by omega)) e),?_,?_,?_⟩
    · exact diff (by omega) (by omega) (by omega) (by omega) ab ad (by omega)
    · exact diff (by omega) (by omega) (by omega) (by omega) ab bd (by omega)
    · exact diff (by omega) (by omega) (by omega) (by omega) ad bd (by omega)
  have joint (i : ℕ) (lo : 1 ≤ i) (hi : i < m) : f (2*i) ∈ Y := by
    by_contra out
    have left := h.out _ (mem_univ _) out _ _
      (tri (i-1) (2*i) (2*i-2) (2*i-1) (by omega) (by omega) (by omega) (by omega) (by omega))
    have right := h.out _ (mem_univ _) out _ _
      (tri i (2*i) (2*i+1) (2*i+2) (by omega) (by omega) (by omega) (by omega) (by omega))
    have dis (b d : ℕ) (hb : 2*i-2 ≤ b ∧ b < 2*i) (hd : 2*i < d ∧ d ≤ 2*i+2) :
        c (f (2*i)) (f b) ≠ c (f (2*i)) (f d) :=
      diff (by omega) (by omega) (by omega) (by omega)
        ⟨by omega,i-1,by omega,by omega,by omega,by omega,by omega⟩
        ⟨by omega,i,by omega,by omega,by omega,by omega,by omega⟩ (by omega)
    rcases left with l|l <;> rcases right with r|r <;>
      exact dis _ _ (by omega) (by omega) (l.trans r.symm)

  have edge (i : ℕ) (lo : 1 ≤ i) (hi : i+1 < m) :
      Live w (w (r+2)) a j q (f (2*i)) (f (2*(i+1))) (c (f (2*i)) (f (2*(i+1)))) :=
    h.hub _ (joint i lo (by omega)) _ (joint (i+1) (by omega) (by omega)) _
      (tri i (2*i) (2*(i+1)) (2*i+1) (by omega) (by omega) (by omega) (by omega) (by omega))
  have neq (i : ℕ) (lo : 1 ≤ i) (hi : i+2 < m) :
      c (f (2*i)) (f (2*(i+1))) ≠ c (f (2*(i+1))) (f (2*(i+1+1))) :=
    diff (by omega) (by omega) (by omega) (by omega)
      ⟨by omega,i,by omega,by omega,by omega,by omega,by omega⟩
      ⟨by omega,i+1,by omega,by omega,by omega,by omega,by omega⟩ (by omega)
  have trim (b : ℕ) (hb : b+2 ≤ r) (i : ℕ) (lo : b+1 ≤ i) (hi : i+b < m) :
      a (f (2*i)) < w (2*r-b) := by
    induction b generalizing i with
    | zero => exact all _ (joint i lo (by omega))
    | succ b ih =>
      let d := 2*r-(b+1)
      have l := ih (by omega) (i-1) (by omega) (by omega)
      have t := ih (by omega) (i+1) (by omega) (by omega)
      rw [show 2*r-b=d+1 by unfold d;omega] at l t
      have e := edge (i-1) (by omega) (by omega)
      have ne := neq (i-1) (by omega) (by omega)
      rw [show i-1+1=i by omega] at e ne
      by_contra! high
      have ld : r+2 ≤ d := by unfold d;omega
      exact ne ((e.flip.charge mono ld high l).trans
        ((edge i (by omega) (by omega)).charge mono ld high t).symm)
  have central (i) (lo : r-1 ≤ i) (hi : i ≤ r+1) : a (f (2*i)) < w (r+2) := by
    rw [show r+2=2*r-(r-2) by omega]
    exact trim (r-2) (by omega) i (by omega) (by omega)
  have fixed (i) (lo : r-1 ≤ i) (hi : i ≤ r) :
      c (f (2*i)) (f (2*(i+1))) = j :=
    (edge i (by omega) (by omega)).locked (central i lo (by omega)) (central _ (by omega) (by omega))
  exact neq (r-1) (by omega) (by omega) ((fixed _ le_rfl (by omega)).trans
    (fixed (r-1+1) (by omega) (by omega)).symm)

end Rainbow.Cascade
