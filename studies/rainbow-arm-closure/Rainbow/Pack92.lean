import Rainbow.Board92

/-! Repeatedly join two arms at a fresh centre. The sets of used vertices
and of used colours are both carried across all components. -/

open Finset
namespace Rainbow.Ranks
open Long (Run Supply Clear)
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S U : Finset V} {F : Finset C} {c : V → V → C}
  {r q l R : ℕ}

/-- The centre may depend on the deleted set. It must work for every
    subsequent choice of forbidden vertices and colours. -/
def Store (c : V → V → C) (S : Finset V) (r R : ℕ) :=
  ∀ U : Finset V, U.card ≤ R → ∃ v ∈ S \ U, Supply c (S \ U) v r R

noncomputable def reserve (r q : ℕ) : ℕ := (6*r+3)*(q+2)

lemma Store.next (s : Store c S r R) (sc : ∀ u v, c u v = c v u)
    (us : 2*r+1 + U.card ≤ R) (fs : 3*r + F.card ≤ R) :
    ∃ v w, Clear c (S \ U) (2*r) v w U F := by
  obtain ⟨z,hz,g⟩ := s U (by omega)
  obtain ⟨v,T,P,p,tx,pf⟩ := g U F (by omega) (by omega) (mem_sdiff.mp hz).2
  have := p.count
  rw [two_mul]
  exact ⟨v,continueAt (p.reverse sc) g (by omega) (by omega) tx pf⟩

lemma extend_disjoint {W : Type*} [DecidableEq W] {T : ℕ → Finset W} {J : Finset W}
    (old : ∀ i < l, ∀ j < l, i ≠ j → Disjoint (T i) (T j))
    (fresh : Disjoint J ((range l).biUnion T)) :
    ∀ i < l+1, ∀ j < l+1, i ≠ j →
      Disjoint (if i=l then J else T i) (if j=l then J else T j) := by
  have sep (i : ℕ) (hi : i < l) : Disjoint J (T i) :=
    disjoint_left.mpr fun _ hx hy => disjoint_left.mp fresh hx
      (mem_biUnion.mpr ⟨i,mem_range.mpr hi,hy⟩)
  intro i hi j hj ne
  split_ifs with a b b
  · omega
  · exact sep _ (by omega)
  · exact (sep _ (by omega)).symm
  exact old _ (by omega) _ (by omega) ne

/-- Disjoint supports are certified for full-length runs. Their prefixes
    may subsequently be selected independently, without recolouring. -/
theorem Store.packClear (s : Store c S r (reserve r q)) (sc : ∀ u v, c u v = c v u)
    {A : Finset V} {B : Finset C} (atop : A.card ≤ 6*r+3) (btop : B.card ≤ 6*r+3) :
    ∃ (T : ℕ → Finset V) (P : ℕ → Finset C),
      (∀ i < q, Disjoint (T i) A ∧ Disjoint (P i) B) ∧
      (∀ i < q, ∃ X ⊆ S, ∃ v w, Run c X (2*r) v w (T i) (P i)) ∧
      (∀ i < q, ∀ j < q, i ≠ j → Disjoint (T i) (T j)) ∧
      (∀ i < q, ∀ j < q, i ≠ j → Disjoint (P i) (P j)) := by
  suffices ∀ l ≤ q, ∃ (T : ℕ → Finset V) (P : ℕ → Finset C),
      (∀ i < l, Disjoint (T i) A ∧ Disjoint (P i) B) ∧
      (∀ i < l, ∃ X ⊆ S, ∃ v w, Run c X (2*r) v w (T i) (P i)) ∧
      (∀ i < l, ∀ j < l, i ≠ j → Disjoint (T i) (T j)) ∧
      (∀ i < l, ∀ j < l, i ≠ j → Disjoint (P i) (P j)) from this q le_rfl
  intro l
  induction l with
  | zero =>
    exact fun _ => ⟨fun _ => ∅,fun _ => ∅,by simp⟩
  | succ l ih =>
    intro le
    obtain ⟨T,P,clear,g,u,f⟩ := ih (by omega)
    have lim (i) (hi : i ∈ range l) :
        (T i).card ≤ 6*r+1 ∧ (P i).card ≤ 6*r+1 := by
      obtain ⟨X,_,v,w,p⟩ := g i (mem_range.mp hi)
      have := p.count
      omega
    let U := (range l).biUnion T
    let F := (range l).biUnion P
    have us : U.card ≤ l*(6*r+1) := by
      rw [← card_range l]
      exact card_biUnion_le_card_mul _ _ _ (fun i hi => (lim i hi).1)
    have fs : F.card ≤ l*(6*r+1) := by
      rw [← card_range l]
      exact card_biUnion_le_card_mul _ _ _ (fun i hi => (lim i hi).2)
    have room : (6*r+3) + (l*(6*r+1) + (6*r+3)) ≤ reserve r q := by
      unfold reserve
      linarith only [le,Nat.mul_le_mul_left r le,Nat.zero_le l,Nat.zero_le r]
    obtain ⟨v,w,Y,D,p,t,d⟩ := s.next sc (U:=U ∪ A) (F:=F ∪ B)
      (by have := card_union_le U A; omega) (by have := card_union_le F B; omega)
    obtain ⟨tu,ta⟩ := disjoint_union_right.mp t
    obtain ⟨df,db⟩ := disjoint_union_right.mp d
    refine ⟨fun i => if i=l then Y else T i,fun i => if i=l then D else P i,?_,?_,
      extend_disjoint u tu,extend_disjoint f df⟩
    · intro i hi
      by_cases e : i=l
      · simpa only [if_pos e] using And.intro ta db
      simpa only [if_neg e] using clear i (by omega)
    intro i hi
    by_cases e : i=l
    · simp only [if_pos e]
      exact ⟨_,sdiff_subset,_,_,p⟩
    simp only [if_neg e]
    exact g i (by omega)

lemma suffix_run {X : Finset V} {v w : V} {n : ℕ}
    (p : Run c S n v w X F) (len : l ≤ n) :
    ∃ x y Y P, Run c S l x y Y P := by
  induction p with
  | nil hv =>
    rw [show l=0 by omega]
    exact ⟨_,_,_,_,Run.nil hv⟩
  | @step n u v x w T P hv b tail a d e ih =>
    by_cases small : l ≤ n
    · exact ih small
    rw [show l=n+1 by omega]
    exact ⟨_,_,_,_,Run.step hv b tail a d e⟩

end Rainbow.Ranks
