import Rainbow.Labels
import Rainbow.Pack92

/-! A prescribed root may occur arbitrarily often. In each arm only its
zeroth vertex is exempted from the exclusions. -/
open Finset
namespace Rainbow.Spectrum
open Long Ranks ChainRate
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S A : Finset V} {B : Finset C} {c : V → V → C}
  {r m l L : ℕ} {root : ℕ → V}

noncomputable def budget (r q m : ℕ) := q + q*q + m*(3*r+1) + 1

theorem pack (sa : ∀ i < m, root i ∈ A)
    (ok : ∀ i < m, Supply c S (root i) r L)
    (room : A.card + B.card + m*(3*r+1) ≤ L) :
    ∃ (T : ℕ → Finset V) (P : ℕ → Finset C),
      (∀ i < m, Disjoint (T i) A ∧ Disjoint (P i) B) ∧
      (∀ i < m, ∃ w X, Run c S r (root i) w X (P i) ∧ T i = X.erase (root i)) ∧
      (∀ i < m, ∀ j < m, i ≠ j → Disjoint (T i) (T j)) ∧
      (∀ i < m, ∀ j < m, i ≠ j → Disjoint (P i) (P j)) := by
  induction m with
  | zero => exact ⟨fun _ => ∅,fun _ => ∅,by simp⟩
  | succ m ih =>
    rw [Nat.succ_mul] at room
    obtain ⟨T,P,clear,runs,vertices,colours⟩ := ih
      (fun i hi => sa i (by omega)) (fun i hi => ok i (by omega)) (by omega)
    let U := (range m).biUnion T
    let F := (range m).biUnion P
    have lim (i) (hi : i ∈ range m) : (T i).card ≤ 3*r+1 ∧ (P i).card ≤ 3*r+1 := by
      obtain ⟨_,_,p,e⟩ := runs i (mem_range.mp hi)
      rw [e]
      have := p.count
      exact ⟨card_erase_le.trans (by omega),by omega⟩
    have us : U.card ≤ m*(3*r+1) := by
      rw [← card_range m]
      exact card_biUnion_le_card_mul _ _ _ (fun i hi => (lim i hi).1)
    have fs : F.card ≤ m*(3*r+1) := by
      rw [← card_range m]
      exact card_biUnion_le_card_mul _ _ _ (fun i hi => (lim i hi).2)
    have fresh : root m ∉ U := by
      intro h
      obtain ⟨i,hi,e⟩ := mem_biUnion.mp h
      exact disjoint_left.mp (clear i (mem_range.mp hi)).1 e (sa m (by omega))
    obtain ⟨w,X,Q,p,dx,dq⟩ := ok m (by omega) (U ∪ A.erase (root m)) (F ∪ B)
      ((card_union_le ..).trans (Nat.add_le_add us card_erase_le |>.trans (by omega)))
      ((card_union_le ..).trans (by omega)) (by simp [fresh])
    obtain ⟨du,da⟩ := disjoint_union_right.mp dx
    obtain ⟨df,db⟩ := disjoint_union_right.mp dq
    let Y := X.erase (root m)
    have ya : Disjoint Y A := disjoint_left.mpr fun v hv av =>
      disjoint_left.mp da (mem_erase.mp hv).2 (mem_erase.mpr ⟨(mem_erase.mp hv).1,av⟩)
    have yu : Disjoint Y U := disjoint_of_subset_left (erase_subset ..) du
    refine ⟨fun i => if i=m then Y else T i,fun i => if i=m then Q else P i,?_,?_,
      extend_disjoint vertices yu,extend_disjoint colours df⟩
    · intro i hi
      by_cases e : i=m
      · simpa only [if_pos e] using And.intro ya db
      simpa only [if_neg e] using clear i (by omega)
    intro i hi
    by_cases e : i=m
    · subst i
      simp only [if_pos rfl]
      exact ⟨w,X,p,rfl⟩
    simp only [if_neg e]
    exact runs i (by omega)

/-- A labelling with the meeting point explicitly fixed. -/
def Arm (c : V → V → C) (g : ℕ → V) (a : V) (l : ℕ) (T : Finset V) (P : Finset C) :=
  g 0 = a ∧ (∀ x ≤ 2*l, x ≠ 0 → g x ∈ T) ∧
  (∀ x ≤ 2*l, ∀ y ≤ 2*l, g x = g y → x=y) ∧
  (∀ x y, loose l x y → c (g x) (g y) ∈ P) ∧
  ∀ x y, loose l x y → ∀ z w, loose l z w →
    c (g x) (g y) = c (g z) (g w) → (x=z ∧ y=w) ∨ (x=w ∧ y=z)

lemma lab {v w : V} {T : Finset V} {P : Finset C} (sc : ∀ u v, c u v = c v u)
    (p : Run c S r v w T P) (le : l ≤ r) :
    ∃ g, Arm c g v l (T.erase v) P := by
  obtain ⟨g,start,im,inj,pay,rain⟩ := label sc p
  have sort (x y) (e : loose l x y) : Ordered r x y ∨ Ordered r y x := by
    obtain ⟨ne,t,h,a,b,d,u⟩ := e
    rcases lt_or_gt_of_ne ne with z|z
    · exact .inl ⟨⟨ne,t,h.trans_le le,a,b,d,u⟩,z⟩
    exact .inr ⟨⟨ne.symm,t,h.trans_le le,d,u,a,b⟩,z⟩
  refine ⟨g,start,?_,fun x hx y hy => inj _ (by omega) _ (by omega),?_,?_⟩
  · intro x hx ne
    exact mem_erase.mpr ⟨fun e => ne (inj _ (by omega) 0 (by omega) (e.trans start.symm)),im _ (by omega)⟩
  · intro x y e
    rcases sort x y e with a|a
    · exact pay _ _ a
    rw [sc];exact pay _ _ a
  intro x y a z w b e
  rcases sort x y a with l|l <;> rcases sort z w b with t|t
  · exact .inl (rain _ _ l _ _ t e)
  · exact .inr (rain _ _ l _ _ t (e.trans (sc ..)))
  · exact .inr (rain _ _ l _ _ t ((sc ..).trans e)).symm
  exact .inl (rain _ _ l _ _ t ((sc ..).trans (e.trans (sc ..)))).symm

end Rainbow.Spectrum
