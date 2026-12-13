import Rainbow.Frame100

/-! Work in the vertex labels of the final graph. A piece sees the
arms assigned to its vertices, and has its own active set. -/
open Finset
namespace Rainbow.Substitution
open Spectrum Profile
variable {P : Profile} {G : ℕ → ℕ → Prop} {X Y D E B : Finset ℕ} {r s : ℕ}

def Silent {Z : Type*} (D : Finset Z) (G : Z → Z → Prop) :=
  ∀ a ∈ D, ∀ b ∈ D, ¬ G a b

def Apart (X Y : Finset ℕ) (G : ℕ → ℕ → Prop) :=
  Disjoint X Y ∧ ∀ a ∈ X, ∀ b ∈ Y, ¬ G a b ∧ ¬ G b a

lemma Apart.sub (z : Apart X Y G) (a : D ⊆ X) (b : E ⊆ Y) : Apart D E G :=
  ⟨z.1.mono a b,fun _ u _ v => z.2 _ (a u) _ (b v)⟩

lemma Apart.side (z : Apart X Y G) {a b : ℕ} (ha : a ∈ X ∪ Y) (hb : b ∈ X ∪ Y)
    (e : G a b) : (a ∈ X ∧ b ∈ X) ∨ (a ∈ Y ∧ b ∈ Y) := by
  rcases mem_union.mp ha with h|h <;> rcases mem_union.mp hb with k|k
  · exact .inl ⟨h,k⟩
  · exact ((z.2 _ h _ k).1 e).elim
  · exact ((z.2 _ k _ h).2 e).elim
  exact .inr ⟨h,k⟩

theorem Apart.none (z : Apart D E G) : Silent (D ∪ E) G ↔ Silent D G ∧ Silent E G := by
  constructor
  · intro t
    exact ⟨fun _ a _ b => t _ (mem_union_left _ a) _ (mem_union_left _ b),
      fun _ a _ b => t _ (mem_union_right _ a) _ (mem_union_right _ b)⟩
  rintro ⟨d,e⟩ a ha b hb g
  exact (z.side ha hb g).elim (fun h => d _ h.1 _ h.2 g) (fun h => e _ h.1 _ h.2 g)

theorem Apart.few (z : Apart D E G) :
    FewEdges (D ∪ E) G ↔ FewEdges D G ∧ FewEdges E G ∧ (Silent D G ∨ Silent E G) := by
  constructor
  · intro t
    have l (i) (a : i ∈ D) := mem_union_left E a
    have u (i) (a : i ∈ E) := mem_union_right D a
    refine ⟨fun _ a _ b g _ p _ q => t _ (l _ a) _ (l _ b) g _ (l _ p) _ (l _ q),
      fun _ a _ b g _ p _ q => t _ (u _ a) _ (u _ b) g _ (u _ p) _ (u _ q),?_⟩
    by_cases h : Silent D G
    · exact .inl h
    unfold Silent at h
    push_neg at h
    obtain ⟨a,ha,b,hb,g⟩ := h
    right
    intro v hv w hw e
    rcases t _ (l _ ha) _ (l _ hb) g _ (u _ hv) _ (u _ hw) e with h|h
    · exact disjoint_left.mp z.1 (h.1 ▸ ha : v ∈ D) hv
    exact disjoint_left.mp z.1 (h.1 ▸ ha : w ∈ D) hw
  rintro ⟨d,e,h⟩ a ha b hb g v hv w hw k
  rcases z.side ha hb g with u|u <;> rcases z.side hv hw k with t|t
  · exact d _ u.1 _ u.2 g _ t.1 _ t.2 k
  · exact (h.elim (fun m => m _ u.1 _ u.2 g) (fun m => m _ t.1 _ t.2 k)).elim
  · exact (h.elim (fun m => m _ t.1 _ t.2 k) (fun m => m _ u.1 _ u.2 g)).elim
  exact e _ u.1 _ u.2 g _ t.1 _ t.2 k

lemma larger (a : D ⊆ E) (r i : ℕ) : height D r i ≤ height E r i := by
  unfold height
  by_cases t : i ∈ D
  · rw [if_pos t,if_pos (a t)]
  rw [if_neg t];split <;> omega

lemma Frame.light (f : Frame P G X D r) (a) (ha : a < P.m) (h : P.parent a ∈ X) :
    P.len a ≤ r :=
  (f.cap a ha h).trans (by unfold height;split <;> omega)

lemma Frame.liftHeld (f : Frame P G X D r) (a : D ⊆ B) (i) (hi : i ∈ D) :
    P.Twin 1 i ∧ (P.Twin r i ∨ ∃ v ∈ B, ∃ w ∈ B, v ≠ w ∧ G i v ∧ G i w) := by
  obtain ⟨p,q⟩ := f.held _ hi
  refine ⟨p,q.imp_right ?_⟩
  rintro ⟨v,hv,w,hw,g⟩
  exact ⟨v,a hv,w,a hw,g⟩

/-- Join equal depths, allowing common active vertices and extra
internal vertices of any degree at least two. All incidences are checked
in the final graph. -/
theorem Frame.splice (f : Frame P G X D r) (g : Frame P G Y E r)
    (cut : Closed (X ∪ Y ∪ B) (D ∪ E ∪ B) G)
    (small : ∀ a < P.m, P.parent a ∈ B → P.len a ≤ r)
    (via : ∀ i ∈ B, P.Twin 1 i ∧ ∃ v ∈ D ∪ E ∪ B, ∃ w ∈ D ∪ E ∪ B,
      v ≠ w ∧ G i v ∧ G i w) : Frame P G (X ∪ Y ∪ B) (D ∪ E ∪ B) r := by
  have l : D ⊆ D ∪ E ∪ B := subset_union_left.trans subset_union_left
  have u : E ⊆ D ∪ E ∪ B := subset_union_right.trans subset_union_left
  obtain ⟨i,hi,t⟩ := f.anchor
  refine ⟨union_subset_union (union_subset_union f.sub g.sub) Subset.rfl,⟨i,l hi,t⟩,cut,?_,?_⟩
  · intro a ha m
    rcases mem_union.mp m with b|b
    · exact (mem_union.mp b).elim (fun e => (f.cap a ha e).trans (larger l ..))
        (fun e => (g.cap a ha e).trans (larger u ..))
    rw [height,if_pos (mem_union_right _ b)]
    exact small _ ha b
  intro a ha
  rcases mem_union.mp ha with b|b
  · exact (mem_union.mp b).elim (f.liftHeld l a) (g.liftHeld u a)
  exact ⟨(via _ b).1,.inr (via _ b).2⟩

theorem Frame.equal (f : Frame P G X D r) (g : Frame P G Y E r) (z : Apart X Y G) :
    Frame P G (X ∪ Y) (D ∪ E) r := by
  have cut : Closed (X ∪ Y) (D ∪ E) G := by
    intro a ha b hb e
    rcases z.side ha hb e with ⟨u,v⟩|⟨u,v⟩
    · have out (i) (h : i ∈ X) : i ∉ E := fun l => disjoint_left.mp z.1 h (g.sub l)
      simpa only [mem_union,out a u,out b v,or_false] using f.cut _ u _ v e
    have out (i) (h : i ∈ Y) : i ∉ D := fun l => disjoint_left.mp z.1 (f.sub l) h
    simpa only [mem_union,out a u,out b v,false_or] using g.cut _ u _ v e
  simpa only [union_empty] using f.splice g (B:=∅) (by simpa only [union_empty] using cut)
    (by simp) (by simp)

theorem Frame.dominates (f : Frame P G X D r) (g : Frame P G Y E s) (z : Apart X Y G)
    (lt : s < r) : Frame P G (X ∪ Y) D r := by
  refine ⟨f.sub.trans subset_union_left,f.anchor,?_,?_,f.held⟩
  · intro a ha b hb e
    rcases z.side ha hb e with ⟨u,v⟩|⟨u,v⟩
    · exact f.cut _ u _ v e
    exact ⟨fun h => (disjoint_left.mp z.1 (f.sub h) u).elim,
      fun h => (disjoint_left.mp z.1 (f.sub h) v).elim⟩
  intro a ha m
  rcases mem_union.mp m with u|u
  · exact f.cap a ha u
  exact (g.light a ha u).trans (by unfold height; split <;> omega)

/-- A scalar rule for arbitrary disjoint sums. -/
theorem combine (f : Frame P G X D r) (g : Frame P G Y E s) (z : Apart X Y G) :
    ∃ A, Frame P G (X ∪ Y) A (max r s) ∧
      (Silent A G ↔ (s ≤ r → Silent D G) ∧ (r ≤ s → Silent E G)) ∧
      (FewEdges A G ↔ (s ≤ r → FewEdges D G) ∧ (r ≤ s → FewEdges E G) ∧
        (r=s → Silent D G ∨ Silent E G)) := by
  rcases lt_trichotomy r s with l|l|l
  · have rev : Apart Y X G := ⟨z.1.symm,fun a ha b hb => (z.2 b hb a ha).symm⟩
    rw [max_eq_right l.le]
    refine ⟨E,by rw [union_comm];exact g.dominates f rev l,?_⟩
    simp [l.le,not_le.mpr l,l.ne]
  · subst s
    rw [max_self]
    have a := z.sub f.sub g.sub
    exact ⟨D ∪ E,f.equal g z,by simpa using a.none,by simpa using a.few⟩
  rw [max_eq_left l.le]
  refine ⟨D,f.dominates g z l,?_⟩
  simp [l.le,not_le.mpr l,l.ne']

end Rainbow.Substitution
