import Rainbow.Realize
import Rainbow.Simultaneous
import Rainbow.UpperCuts

/-!
# A block of vertices seen identically from outside

A cut plan supplies the colours inside X. Each vertex of X chooses one
colour for all its edges to Y. The clique Y is monochromatic. Both
induced colourings avoid rainbow cycles, while crossing cycles may exist.
-/

open Finset
namespace Rainbow

def TwinPartition {V C : Type*} [Fintype V] [DecidableEq V]
    (c : V → V → C) (Y : Finset V) : Prop :=
  (∀ u, u ∉ Y → ∀ a ∈ Y, ∀ b ∈ Y, c u a = c u b) ∧
  (∀ l, 3 ≤ l → ¬ RingIn c Y ∅ l) ∧
  (∀ l, 3 ≤ l → ¬ RingIn c (univ \ Y) ∅ l)

namespace ModuleColor
variable {V : Type*} [DecidableEq V] {k : ℕ}
  {X Y : Finset V} {c d : V → V → Fin k} {j : Fin k}

/-- Assign colours to the outside vertices with exact multiplicities.
This is the finite allocation argument from Rainbow.AnyBudget. -/
private theorem assign (d : Fin k) (w : Fin k → ℕ) (I : Finset (Fin k))
    (S : Finset V) (hs : (∑ i ∈ I, w i) = S.card) :
    ∃ f : V → Fin k, ∀ i, (S.filter fun x => f x = i).card = if i ∈ I then w i else 0 := by
  induction I using Finset.induction_on generalizing S with
  | empty =>
    have : S = ∅ := card_eq_zero.mp (by simpa using hs.symm)
    exact ⟨fun _ => d, by simp [this]⟩
  | @insert i I hi ih =>
    rw [sum_insert hi] at hs
    obtain ⟨T,sub,ht⟩ := exists_subset_card_eq (show w i ≤ S.card by omega)
    obtain ⟨f,hf⟩ := ih (S \ T) (by rw [card_sdiff sub]; omega)
    refine ⟨fun x => if x ∈ T then i else f x, ?_⟩
    intro j
    rw [← sdiff_union_of_subset sub,filter_union,
      card_union_of_disjoint (Disjoint.mono (filter_subset _ _) (filter_subset _ _) sdiff_disjoint)]
    have hr : (S \ T).filter (fun x => (if x ∈ T then i else f x) = j) =
        (S \ T).filter (fun x => f x = j) := by
      apply filter_congr
      intro x hx
      rw [if_neg (mem_sdiff.mp hx).2]
    have hl : T.filter (fun x => (if x ∈ T then i else f x) = j) =
        T.filter (fun _ => i = j) := by
      apply filter_congr
      intro x hx
      rw [if_pos hx]
    rw [hr,hl,hf]
    by_cases h : i = j
    · subst j
      simp [hi,ht]
    · simp [h,Ne.symm h]

private noncomputable def weight (c : V → V → Fin k) (X Y : Finset V) (i : Fin k) :=
  ∑ u ∈ X, ∑ v ∈ Y, if u ≠ v ∧ c u v = i then 1 else 0

private lemma inner (eq : ∀ u ∈ X, ∀ v ∈ X, c u v = d u v) (i : Fin k) :
    weight c X X i = mass d X {i} := by
  simp only [weight,mass,pairs,card_filter,sum_product,mem_singleton]
  refine sum_congr rfl (fun u hu => sum_congr rfl (fun v hv => ?_))
  rw [eq u hu v hv]

private lemma outer (sym : ∀ u v, c u v = c v u)
    (dis : Disjoint X Y) (p : V → Fin k) (col : ∀ u ∈ X, ∀ v ∈ Y, c u v = p u) (i : Fin k) :
    weight c X Y i + weight c Y X i = 2 * ((X.filter fun u => p u = i).card * Y.card) := by
  have swap : weight c Y X i = weight c X Y i := by
    unfold weight
    rw [sum_comm]
    refine sum_congr rfl (fun u _ => sum_congr rfl (fun v _ => ?_))
    simp only [sym v u,ne_comm (a := v)]
  rw [swap,← two_mul]
  apply congrArg (2 * ·)
  rw [← smul_eq_mul,← sum_const,sum_filter]
  apply sum_congr rfl
  intro u hu
  have row : (∑ v ∈ Y, if u ≠ v ∧ c u v = i then 1 else 0) =
      ∑ _v ∈ Y, if p u = i then 1 else 0 := by
    refine sum_congr rfl (fun v hv => ?_)
    have ne : u ≠ v := fun e => disjoint_left.mp dis hu (e.symm ▸ hv)
    simp [ne,col u hu v hv]
  rw [row]
  by_cases h : p u = i <;> simp [h]

private lemma mono (col : ∀ u ∈ Y, ∀ v ∈ Y, c u v = j) (i : Fin k) :
    weight c Y Y i = 2 * (if i = j then Y.card.choose 2 else 0) := by
  rw [inner (d := fun _ _ => j) col i,mass]
  by_cases h : i = j
  · subst i
    have eq : pairs (fun _ _ => j) Y {j} = Y.offDiag := by
      ext ⟨u,v⟩
      simp [mem_offDiag]
    rw [eq,offDiag_card,if_pos rfl]
    have t : 2*Y.card.choose 2 + Y.card = Y.card*Y.card := Cuts.twice _
    omega
  have eq : pairs (fun _ _ => j) Y {i} = ∅ := by
    ext ⟨u,v⟩
    simp [Ne.symm h]
  simp [eq,h]

theorem parts (sym : ∀ u v, c u v = c v u) (dis : Disjoint X Y)
    (p : V → Fin k) (xx : ∀ u ∈ X, ∀ v ∈ X, c u v = d u v)
    (xy : ∀ u ∈ X, ∀ v ∈ Y, c u v = p u) (yy : ∀ u ∈ Y, ∀ v ∈ Y, c u v = j)
    (i : Fin k) :
    mass c (X ∪ Y) {i} = mass d X {i} +
      2 * ((X.filter fun u => p u = i).card * Y.card) +
      2 * (if i = j then Y.card.choose 2 else 0) := by
  have split : mass c (X ∪ Y) {i} =
      weight c X X i + weight c X Y i + (weight c Y X i + weight c Y Y i) := by
    simp only [mass,pairs,card_filter,sum_product,mem_singleton,weight,sum_union dis,
      sum_add_distrib]
  rw [split,inner xx i,mono yy i]
  have := outer sym dis p xy i
  omega

omit [DecidableEq V] in
private lemma restrict_cycle (eq : ∀ u ∈ X, ∀ v ∈ X, c u v = d u v) {l : ℕ}
    (cycle : RingIn c X ∅ l) : RingIn d X ∅ l := by
  obtain ⟨a,cl,vi,ei,mem⟩ := cycle
  refine ⟨a,cl,vi,ei.congr ?_,fun i hi => ⟨(mem i hi).1,by simp⟩⟩
  intro i hi
  have il := mem_range.mp hi
  apply eq _ (mem i il).1
  rcases Nat.lt_or_eq_of_le (show i+1 ≤ l by omega) with lt|e
  · exact (mem _ lt).1
  rw [e,cl]
  exact (mem 0 (by omega)).1

end ModuleColor

/-- The prescribed costs split into the internal cut plan, the whole
rows entering Y, and the single colour of the internal clique Y. -/
theorem module_realize {k n x t : ℕ} (hk : 1 ≤ k) (hn : n = x+t)
    {e f g : Fin k → ℕ} {j : Fin k} (p : Plan x f) (hg : (∑ i, g i) = x)
    (pay : ∀ i, e i = f i + g i*t + if i = j then t.choose 2 else 0) :
    ∃ c : Fin n → Fin n → Fin k, Matches e c ∧ ∃ Y : Finset (Fin n), TwinPartition c Y := by
  obtain ⟨Y,sub,hy⟩ := exists_subset_card_eq
    (show t ≤ (univ : Finset (Fin n)).card by rw [card_univ,Fintype.card_fin]; omega)
  let X := univ \ Y
  have hx : X.card = x := by
    unfold X
    rw [card_sdiff sub,card_univ,Fintype.card_fin]
    omega
  have dis : Disjoint X Y := sdiff_disjoint
  have allXY : X ∪ Y = univ := sdiff_union_of_subset sub
  obtain ⟨d,sd,wd,nd⟩ := Realization.on_set hk p X hx
  obtain ⟨r,hr⟩ := ModuleColor.assign j g univ X (hg.trans hx.symm)
  let c : Fin n → Fin n → Fin k := fun u v =>
    if u ∈ Y then (if v ∈ Y then j else r v)
    else (if v ∈ Y then r u else d u v)
  have sym (u v : Fin n) : c u v = c v u := by
    by_cases hu : u ∈ Y <;> by_cases hv : v ∈ Y <;> simp [c,hu,hv,sd u v]
  have xx : ∀ u ∈ X, ∀ v ∈ X, c u v = d u v := by
    intro u hu v hv
    simp [c,(mem_sdiff.mp hu).2,(mem_sdiff.mp hv).2]
  have xy : ∀ u ∈ X, ∀ v ∈ Y, c u v = r u := by
    intro u hu v hv
    simp [c,(mem_sdiff.mp hu).2,hv]
  have yy : ∀ u ∈ Y, ∀ v ∈ Y, c u v = j := by
    intro u hu v hv
    simp [c,hu,hv]
  refine ⟨c,⟨sym,?_⟩,Y,?_,?_,?_⟩
  · intro i
    have a := ModuleColor.parts sym dis r xx xy yy i
    rw [allXY,wd,hr,if_pos (mem_univ i),hy] at a
    rw [pay,a]
    ring
  · intro u hu a ha b hb
    simp [c,hu,ha,hb]
  · intro l hl cycle
    obtain ⟨a,_,_,diff,_⟩ := ModuleColor.restrict_cycle (d := fun _ _ => j) yy cycle
    have e : 0 = (1 : ℕ) := diff (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) rfl
    omega
  · intro l hl cycle
    exact nd l hl (ModuleColor.restrict_cycle xx cycle)

end Rainbow
