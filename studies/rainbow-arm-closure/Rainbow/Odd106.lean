import Rainbow.Transport106
import Rainbow.Law106
import Rainbow.Sharp100

/-! Open pairs for all depths in the same realization. The upper bound
is for the total number of roots, even without the pair condition. -/
open Finset Filter
namespace Rainbow.Crossing
open Ranks Spectrum Profile Substitution
open Ranks.EvenScale (centres mem_centres)
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
    {S : Finset V} {c : V → V → C}
    {r x L m j i R k : ℕ} {D : Finset ℕ} {G : ℕ → ℕ → Prop} {P : Profile}

noncomputable def oddLabels (r m L R : ℕ) :=
  labels r (L+6+6*r) + 2*weight m L R

theorem oddPool (hr : 2 ≤ r) (px : 1 ≤ x) (hm : 3 ≤ m) (jr : j < r)
    (st : Stock c S r x (oddLabels r m L R)) :
    Pool c S (EvenScale.centres c S (r-j) L) m (R*quota r x j) := by
  obtain ⟨i,ji,ir,B,cap,hit⟩ := pressure (L:=L+6) (Q:=weight m L R) hr px jr st
  have lift (v) (hv : v ∈ EvenScale.centres c S (r-j) (L+6)) : v ∈ EvenScale.centres c S (r-j) L := by
    obtain ⟨a,b⟩ := mem_centres.mp hv
    exact mem_centres.mpr ⟨a,reduceBudget b (by omega)⟩
  refine transport cap (by omega : 1 ≤ r-j) hm (fun _ h => (mem_centres.mp h).1)
    (fun _ g => lift _ g) (fun _ h => (mem_centres.mp h).1) (fun _ g => (mem_centres.mp g).2)
    (fun _ a b => mem_centres.mpr ⟨a,b⟩) (qle px ir) ?_ ?_ ?_ hit
  · unfold quota bulk;apply Nat.pow_le_pow_right px;omega
  · apply (Nat.mul_le_mul_right _ st.2.1).trans
    unfold size ceiling bulk quota
    simp only [← pow_add];apply Nat.pow_le_pow_right px;omega
  · apply (Nat.mul_le_mul_left _ st.2.1).trans
    unfold size bulk quota
    simp only [← pow_add];apply Nat.pow_le_pow_right px;omega

def RichPairs (c : V → V → C) (S : Finset V) (r x m L R : ℕ) :=
  ∀ j < r, Pool c S (EvenScale.centres c S (r-j) L) m (R*quota r x j)

theorem oddVector (hr : 2 ≤ r) (hm : 3 ≤ m) (L R : ℕ) :
    ∃ D : ℕ, 0 < D ∧ ∀ᶠ k : ℕ in atTop, ∃ x : ℕ, 1 ≤ x ∧
      (k:ℝ)^(1+1/(2*(r:ℝ)+1))/D ≤ (size r x:ℝ) ∧
      ∃ e : Fin k → ℕ, (∑ i, e i) = (size r x).choose 2 ∧
        (∃ c : Fin (size r x) → Fin (size r x) → Fin k, Matches e c) ∧
        ∀ c : Fin (size r x) → Fin (size r x) → Fin k, Matches e c →
          RichPairs c univ r x m L R := by
  obtain ⟨D,d,ev⟩ := stocks r (oddLabels r m L R) 0 hr ((labels_pos ..).trans (Nat.le_add_right ..))
  refine ⟨D,d,?_⟩
  filter_upwards [ev] with k e
  obtain ⟨x,px,lo,f,sum,can,all⟩ := e
  refine ⟨x,px,lo,f,sum,can,?_⟩
  intro c p j jr
  apply oddPool hr px hm jr
  simpa only [sdiff_empty] using all c p.1 p.2 ∅ (by simp)

theorem longLaw (hr : 2 ≤ r) (l : ∀ i, ¬ G i i)
    (marked : Marked P D) (short : P.Bounded r) (top : P.Twin r i)
    (plan : Plan D G 5 (range P.q)) (few : FewEdges D G) :
    Exact P.vertices (P.Edge G) (2*r+1) := by
  have up {k} (hk : 1 ≤ k) := PruneRank.upper hr (P.loop l) (odd_conflict hr top) hk
  apply exactOf (C:=16*(r:ℝ)+11) (by positivity)
  · intro k hk
    obtain ⟨N,t,_⟩ := up hk
    exact ⟨N,t⟩
  obtain ⟨M,mp,ev⟩ := oddVector hr (m:=room P.q) (by unfold room;omega)
    (budget r P.q P.m) P.q
  refine ⟨M,mp,?_⟩
  filter_upwards [ev,eventually_ge_atTop 1] with k z hk
  obtain ⟨x,px,b,e,sum,_,all⟩ := z
  obtain ⟨N,t,u⟩ := up hk
  have low : size r x < N := by
    by_contra! ge
    obtain ⟨c,sc,eq,avoid⟩ := t.1 _ ge e sum
    have step := all c ⟨sc,eq⟩ 0 (by omega)
    rw [Nat.sub_zero] at step
    obtain ⟨T,sub,big,can⟩ := step
    have q : P.q < T.card := lt_of_le_of_lt
      (Nat.le_mul_of_pos_right _ (show 0 < quota r x 0 by unfold quota;positivity)) big
    exact avoid (network sc marked short plan few (by unfold room;omega) sub q can)
  refine ⟨N,t,?_⟩
  simpa only [power,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using
    And.intro (b.trans_lt (Nat.cast_lt.mpr low)) u

end Rainbow.Crossing
