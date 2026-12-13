import Rainbow.Peel92
import Rainbow.Separation

/-! Exact effect of all deletion rounds on a loose triangle chain.
We reuse the graph of ChainRate rather than a new interpretation of a triangle. -/

open Finset
namespace Rainbow.PruneRank
open ChainRate
variable {W : Type*} {S : Finset W} {G : W → W → Prop}
  {m x y i d r : ℕ}

lemma Peels.flip {a b : W} (e : Peels S G d a b) (sym : ∀ x y, G x y → G y x) :
    Peels S G d b a := by
  induction d with
  | zero =>
    obtain ⟨l,r,z,a,b,c,h,u,v⟩ := e.start
    exact ⟨r,l,z,b,a,c,sym _ _ h,v,u⟩
  | succ d ih =>
    obtain ⟨a,b,c⟩ := step.mp e
    exact step.mpr ⟨ih a,c,b⟩

lemma loose_sym (m x y : ℕ) (h : loose m x y) : loose m y x := by
  obtain ⟨ne,i,lt,a,b,c,e⟩ := h
  exact ⟨Ne.symm ne,i,lt,c,e,a,b⟩

lemma joint (lo : 1 ≤ i) (hi : i < m) : Hub (range (2*m+1)) (loose m) (2*i) := by
  refine ⟨mem_range.mpr (by omega),?_⟩
  rintro ⟨w,_,hit⟩
  have tri (j a b : ℕ) (hj : j < m)
      (span : 2*j ≤ 2*i ∧ 2*i ≤ 2*j+2 ∧ 2*j ≤ a ∧ a ≤ 2*j+2 ∧ 2*j ≤ b ∧ b ≤ 2*j+2)
      (ne : 2*i ≠ a ∧ 2*i ≠ b ∧ a ≠ b) :
      Triangle (range (2*m+1)) (loose m) (2*i) a b :=
    ⟨mem_range.mpr (by omega),mem_range.mpr (by omega),mem_range.mpr (by omega),
      ⟨ne.1,j,hj,by omega,by omega,by omega,by omega⟩,
      ⟨ne.2.1,j,hj,by omega,by omega,by omega,by omega⟩,
      ⟨ne.2.2,j,hj,by omega,by omega,by omega,by omega⟩⟩
  have l := hit _ _ (tri (i-1) (2*i-2) (2*i-1) (by omega) (by omega) (by omega))
  have r := hit _ _ (tri i (2*i+1) (2*i+2) hi (by omega) (by omega))
  omega

lemma Hub.other {a w : W} (h : Hub S G a) (hw : w ∈ S) :
    ∃ y z, Triangle S G a y z ∧ w ≠ y ∧ w ≠ z := by
  by_contra! none
  exact h.2 ⟨w,hw,fun y z t => or_iff_not_imp_left.mpr (none y z t)⟩

lemma joint_only (h : Hub (range (2*m+1)) (loose m) x) :
    2 ≤ x ∧ x+2 ≤ 2*m ∧ x%2=0 := by
  obtain ⟨a,b,t,_⟩ := h.other h.1
  obtain ⟨u,v,s,_,_⟩ := h.other t.2.1
  have := s.2.2.2.2.2.1
  obtain ⟨_,i,_,_,_,_,_⟩ := t.2.2.2.1
  obtain ⟨_,j,_,_,_,_,_⟩ := s.2.2.2.1
  obtain ⟨_,k,_,_,_,_,_⟩ := s.2.2.2.2.1
  omega

lemma along (lo : d+1 ≤ i) (hi : i+d+2 ≤ m) :
    Peels (range (2*m+1)) (loose m) d (2*i) (2*(i+1)) := by
  induction d generalizing i with
  | zero =>
    exact ⟨joint (by omega) (by omega),joint (by omega) (by omega),2*i+1,
      mem_range.mpr (by omega),mem_range.mpr (by omega),mem_range.mpr (by omega),
      ⟨by omega,i,by omega,by omega,by omega,by omega,by omega⟩,
      ⟨by omega,i,by omega,by omega,by omega,by omega,by omega⟩,
      ⟨by omega,i,by omega,by omega,by omega,by omega,by omega⟩⟩
  | succ d ih =>
    have left := ih (i:=i-1) (by omega) (by omega)
    rw [show i-1+1=i by omega] at left
    have mid := ih (i:=i) (by omega) (by omega)
    have right := ih (i:=i+1) (by omega) (by omega)
    exact step.mpr ⟨mid,⟨_,_,by omega,left.flip (loose_sym _),mid⟩,
      ⟨_,_,by omega,mid.flip (loose_sym _),right⟩⟩

lemma span (h : Peels (range (2*m+1)) (loose m) d x y) :
    2*d+2 ≤ x ∧ x+2*d+2 ≤ 2*m ∧ x%2=0 ∧
    2*d+2 ≤ y ∧ y+2*d+2 ≤ 2*m ∧ y%2=0 ∧ (x+2=y ∨ y+2=x) := by
  induction d generalizing x y with
  | zero =>
    have := joint_only h.start.1
    have := joint_only h.start.2.1
    obtain ⟨_,i,_,_,_,_,_⟩ := h.edge
    omega
  | succ d ih =>
    have side (u) (b : Branch (Peels (range (2*m+1)) (loose m) d) u) :
        2*(d+1)+2 ≤ u ∧ u+2*(d+1)+2 ≤ 2*m := by
      obtain ⟨v,w,ne,l,r⟩ := b
      have := ih l
      have := ih r
      omega
    obtain ⟨a,b,c⟩ := step.mp h
    have := side x b
    have := side y c
    have := ih a
    omega

theorem loose_exact : Peels (range (2*m+1)) (loose m) d x y ↔
    ∃ i, d+1 ≤ i ∧ i+d+2 ≤ m ∧
      ((x=2*i ∧ y=2*(i+1)) ∨ (y=2*i ∧ x=2*(i+1))) := by
  constructor
  · intro e
    obtain ⟨_,_,_,_,_,_,h|h⟩ := span e
    · exact ⟨x/2,by omega⟩
    · exact ⟨y/2,by omega⟩
  rintro ⟨i,lo,hi,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact along lo hi
  exact (along lo hi).flip (loose_sym m)

theorem loose_cutoff (hr : 2 ≤ r) :
    ¬ Unique (range (2*m+1)) (loose m) (r-2) ↔ 2*r ≤ m := by
  constructor
  · intro bad
    by_contra! lt
    apply bad
    intro x y z w a b
    obtain ⟨i,_,_,_⟩ := loose_exact.mp a
    obtain ⟨j,_,_,_⟩ := loose_exact.mp b
    omega
  intro hm uni
  have ne := uni _ _ _ _ (along (m:=m) (d:=r-2) (i:=r-1) (by omega) (by omega))
    (along (m:=m) (d:=r-2) (i:=r) (by omega) (by omega))
  omega

theorem center (hr : 2 ≤ r) (hm : 2*r-1 ≤ m) :
    Peels (range (2*m+1)) (loose m) (r-2) (2*(r-1)) (2*r) :=
  loose_exact.mpr ⟨r-1,by omega⟩

theorem center_map (hr : 2 ≤ r) (hm : 2*r-1 ≤ m) (f : ℕ → W)
    (inj : Set.InjOn f ↑(range (2*m+1))) (sub : ∀ x ∈ range (2*m+1), f x ∈ S)
    (map : ∀ x ∈ range (2*m+1), ∀ y ∈ range (2*m+1), loose m x y → G (f x) (f y)) :
    Peels S G (r-2) (f (2*(r-1))) (f (2*r)) :=
  (center hr hm).lift f inj sub map

end Rainbow.PruneRank
