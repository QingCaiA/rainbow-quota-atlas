import Rainbow.LongCore1

open Finset
namespace Rainbow.Packing
open Long
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T X U : Finset V} {P F : Finset C} {c b : V → V → C}
  {v w : V} {d h : ℕ}

/-- Old bans are free. A new pair of short lists may depend on the root. -/
def Fresh (c : V → V → C) (S : Finset V) (F : Finset C) (v : V) (d h : ℕ) :=
  ∀ U : Finset V, ∀ G : Finset C, U.card ≤ h → G.card ≤ h → v ∉ U →
    ∃ w, Clear c S d v w U (F ∪ G)

noncomputable def roots (c : V → V → C) (S : Finset V) (F : Finset C) (d h : ℕ) := by
  classical
  exact S.filter fun v => Fresh c S F v d h

lemma mem_roots : v ∈ roots c S F d h ↔ v ∈ S ∧ Fresh c S F v d h := by
  classical
  exact mem_filter

lemma ordinary : Fresh c S ∅ v d h ↔ Supply c S v d h := by simp [Fresh,Supply]

lemma transfer (g : Run b S d v w T P) (s : S ⊆ X)
    (same : ∀ x y, b x y ∈ P → c x y = b x y) : Run c X d v w T P := by
  induction g with
  | nil hv => exact .nil (s hv)
  | @step n u v x w T P hu blade _ a e dis ih =>
    have a₁ := same u v (mem_union_left _ (by simp [ink]))
    have a₂ := same u x (mem_union_left _ (by simp [ink]))
    have a₃ := same v x (mem_union_left _ (by simp [ink]))
    have eq : ink b u v x = ink c u v x := by simp [ink,a₁,a₂,a₃]
    have q : Blade c X u (v,x) := by
      refine ⟨s blade.left,s blade.right,blade.vl,blade.vr,blade.lr,?_,?_,?_⟩
      · exact show c u v ≠ c u x from by rw [a₁,a₂];exact blade.spokes
      · exact show c u v ≠ c v x from by rw [a₁,a₃];exact blade.first
      exact show c u x ≠ c v x from by rw [a₂,a₃];exact blade.second
    rw [eq] at dis ⊢
    exact .step (s hu) q (ih fun y z l => same _ _ (mem_union_right _ l)) a e dis

lemma freshUp (s : S ⊆ X) (g : Fresh c S F v d h) : Fresh c X F v d h := by
  intro U G u f o
  obtain ⟨w,T,P,q,a,e⟩ := g U G u f o
  exact ⟨w,T,P,transfer q s (fun _ _ _ => rfl),a,e⟩

noncomputable def mask (c : V → V → C) (F : Finset C) (j : C) (x y : V) :=
  if c x y ∈ F then j else c x y

lemma unmask {j : C} (g : Supply (mask c F j) S v d (h+1)) :
    v ∈ S ∧ Fresh c S F v d h := by
  constructor
  · obtain ⟨_,_,_,q,_⟩ := g ∅ ∅ (by simp) (by simp) (by simp)
    exact q.sub q.ends.1
  intro U G u f o
  obtain ⟨w,T,P,q,a,e⟩ := g U (insert j G) (by omega)
    ((card_insert_le ..).trans (by omega)) o
  have skip : j ∉ P := fun h => disjoint_left.mp e h (mem_insert_self ..)
  have sub : Disjoint P F := by
    have key {i : C} (hi : i ∈ P) : ∃ x y, mask c F j x y = i := by
      clear a e skip g o
      induction q with
      | nil => simp at hi
      | @step n u v x w T P _ _ _ _ _ _ ih =>
        rcases mem_union.mp hi with m|m
        · simp only [ink,mem_insert,mem_singleton] at m
          rcases m with rfl|rfl|rfl
          · exact ⟨u,v,rfl⟩
          · exact ⟨u,x,rfl⟩
          exact ⟨v,x,rfl⟩
        exact ih m
    refine disjoint_left.mpr fun i hi banned => ?_
    obtain ⟨x,y,rfl⟩ := key hi
    unfold mask at hi banned
    split at hi <;> rename_i cond
    · exact skip hi
    rw [if_neg cond] at banned
    exact cond banned
  refine ⟨w,T,P,transfer q Subset.rfl ?_,a,disjoint_union_right.mpr
    ⟨sub,e.mono_right (subset_insert ..)⟩⟩
  intro x y m
  unfold mask at m ⊢
  split at m <;> rename_i eq
  · exact (skip m).elim
  exact (if_neg eq).symm

lemma mask_mass {j i : C} (hj : j ∈ F) :
    mass (mask c F j) S {i} =
      if i=j then mass c S F else if i ∈ F then 0 else mass c S {i} := by
  split_ifs with e h
  · subst i
    unfold mass
    congr 1
    ext ⟨x,y⟩
    by_cases g : c x y ∈ F
    · simp [mem_pairs,mask,g]
    have ne : c x y ≠ j := fun q => g (q.symm ▸ hj)
    simp [mem_pairs,mask,g,ne]
  · apply card_eq_zero.mpr
    by_contra no
    obtain ⟨⟨x,y⟩,l⟩ := nonempty_iff_ne_empty.mpr no
    have t := mem_singleton.mp (mem_pairs.mp l).2.2.2
    unfold mask at t
    split at t <;> rename_i cond
    · exact e t.symm
    exact cond (t.symm ▸ h)
  unfold mass
  congr 1
  ext ⟨x,y⟩
  by_cases g : c x y ∈ F
  · have ne : c x y ≠ i := fun q => h (q ▸ g)
    simp [mem_pairs,mask,g,ne,Ne.symm e]
  simp [mem_pairs,mask,g]

end Rainbow.Packing
