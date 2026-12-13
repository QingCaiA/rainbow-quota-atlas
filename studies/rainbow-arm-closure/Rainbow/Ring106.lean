import Rainbow.Paths106
import Rainbow.Geometry96

/-! A bare path 0,...,n with its other arc of length t+1 marked.
The graph of direct edges on the marked vertices is itself a path. -/
open Finset
namespace Rainbow.Crossing
open Spectrum Profile
variable {n t i j : ℕ}

def arc (k i j : ℕ) := line i j ∨ (i=0 ∧ j=k) ∨ (j=0 ∧ i=k)

lemma arcSym (k i j : ℕ) (e : arc k i j) : arc k j i :=
  e.imp (line_sym i j) Or.symm

lemma arcLoop (hn : 1 ≤ n) (i) : ¬arc n i i := by unfold arc line;omega

noncomputable def terminals (n t : ℕ) := insert 0 (Icc n (n+t))

lemma terminal : i ∈ terminals n t ↔ i=0 ∨ n ≤ i ∧ i ≤ n+t := by
  simp only [terminals,mem_insert,mem_Icc]

lemma span (n t) : terminals n t ∪ verts id n = range (n+t+1) := by
  ext i
  simp only [mem_union,terminal,verts,image_id,mem_range]
  omega

theorem ringPlan (hn : 5 ≤ n) (t : ℕ) :
    Plan (terminals n t) (arc (n+t)) 5 (range (n+t+1)) := by
  have a : Segment (terminals n t) (terminals n t) (arc (n+t)) id n := by
    refine ⟨by omega,fun _ _ _ _ e => e,terminal.mpr (.inl rfl),
      terminal.mpr (.inr ⟨le_rfl,show n ≤ n+t by omega⟩),?_,?_⟩
    · intro i hi lo
      rw [id_eq,terminal];omega
    rw [span]
    intro i hi j hj e
    simp only [mem_range] at hi hj
    rw [terminal,terminal]
    unfold arc line at e
    by_cases k : i < n ∧ i+1=j
    · exact .inr ⟨i,k.1,.inl ⟨rfl,k.2.symm⟩⟩
    by_cases u : j < n ∧ j+1=i
    · exact .inr ⟨j,u.1,.inr ⟨rfl,u.2.symm⟩⟩
    left;omega
  rw [← span]
  exact .add hn .start a

theorem directTree (hn : 5 ≤ n) (t : ℕ) : Forest (terminals n t) (arc (n+t)) := by
  intro T sub non
  rcases (T.erase 0).eq_empty_or_nonempty with empty|ne
  · have all (i) (hi : i ∈ T) : i=0 := by
      by_contra h
      have : i ∈ T.erase 0 := mem_erase.mpr ⟨h,hi⟩
      rw [empty] at this;contradiction
    obtain ⟨a,ha⟩ := non
    exact ⟨a,ha,fun i hi j hj _ _ => (all i hi).trans (all j hj).symm⟩
  let a := (T.erase 0).min' ne
  have m : a ∈ T.erase 0 := min'_mem ..
  obtain ⟨pos,h⟩ := mem_erase.mp m
  have loc := terminal.mp (sub h)
  have bound (i) (hi : i ∈ T) : i=0 ∨ a ≤ i :=
    or_iff_not_imp_left.mpr fun e => min'_le _ _ (mem_erase.mpr ⟨e,hi⟩)
  refine ⟨a,h,?_⟩
  intro i hi j hj e g
  have := bound i hi
  have := bound j hj
  have := terminal.mp (sub hi)
  have := terminal.mp (sub hj)
  unfold arc line at e g
  omega

lemma directFew (hn : 5 ≤ n) : FewEdges (terminals n 0) (arc (n+0)) := by
  simp only [FewEdges,terminal,arc,line]
  intros;omega

lemma directMany (hn : 5 ≤ n) (ht : 1 ≤ t) :
    ¬ FewEdges (terminals n t) (arc (n+t)) := by
  intro one
  have e := one 0 (terminal.mpr (.inl rfl)) (n+t) (terminal.mpr (by omega))
    (.inr (.inl ⟨rfl,rfl⟩)) n (terminal.mpr (by omega)) (n+1)
    (terminal.mpr (by omega)) (.inl (.inl rfl))
  omega

theorem notForest (hn : 2 ≤ n) : ¬Forest (range (n+1)) (arc n) := by
  intro tr
  obtain ⟨x,h,only⟩ := tr _ Subset.rfl ⟨0,mem_range.mpr (by omega)⟩
  have z := mem_range.mp h
  by_cases l : x=0
  · subst x
    have := only 1 (mem_range.mpr (by omega)) n (mem_range.mpr (by omega))
      (.inl (.inl rfl)) (.inr (.inl ⟨rfl,rfl⟩))
    omega
  by_cases r : x=n
  · subst x
    have := only 0 (mem_range.mpr (by omega)) (n-1) (mem_range.mpr (by omega))
      (.inr (.inr ⟨rfl,rfl⟩)) (.inl (.inr (by omega)))
    omega
  have := only (x-1) (mem_range.mpr (by omega)) (x+1) (mem_range.mpr (by omega))
    (.inl (.inr (by omega))) (.inl (.inl rfl))
  omega

end Rainbow.Crossing
