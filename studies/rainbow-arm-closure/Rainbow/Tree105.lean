import Rainbow.Geometry96

open Finset
namespace Rainbow.Stem
open Spectrum Profile
variable {P : Profile} {G : ℕ → ℕ → Prop} {q t r i j : ℕ}

/-- Number a rooted tree in any order in which parents precede children. -/
structure Tree (q : ℕ) (G : ℕ → ℕ → Prop) : Prop where
  sym : ∀ i j, G i j → G j i
  loop : ∀ i, ¬ G i i
  prev : ∀ i, 0 < i → i < q → ∃ j < i, G i j
  unique : ∀ i < q, ∀ j < i, ∀ k < i, G i j → G i k → j=k

/-- The first t sites form a pendant segment ending just before site t.
Site t and its descendants can branch without any uniform bound. -/
structure Handle (q : ℕ) (G : ℕ → ℕ → Prop) (t : ℕ) : Prop extends Tree q G where
  len : t=1 ∨ t=2
  room : t < q
  head : ∀ i ≤ t, ∀ j < i, G i j → j+1=i
  tail : ∀ i < q, t < i → ∀ j < i, G i j → t ≤ j

lemma Tree.forest (b : Tree q G) : Forest (range q) G := by
  intro T sub ne
  let x := T.max' ne
  have hx : x ∈ T := max'_mem ..
  refine ⟨x,hx,?_⟩
  intro y hy z hz e g
  exact b.unique x (mem_range.mp (sub hx)) y
    ((show y ≤ x from le_max' _ _ hy).lt_of_ne (fun a => b.loop x (a ▸ e))) z
    ((show z ≤ x from le_max' _ _ hz).lt_of_ne (fun a => b.loop x (a ▸ g))) e g

lemma Handle.prefix (b : Handle q G t) (u v) (hu : u ≤ t) (hv : v ≤ t)
    (e : G u v) : line u v := by
  rcases lt_trichotomy u v with h|h|h
  · exact .inl (b.head v hv u h (b.sym _ _ e))
  · exact (b.loop v (h ▸ e)).elim
  exact .inr (b.head u hu v h e)

lemma Handle.first (b : Handle q G t) : G 1 0 := by
  obtain ⟨j,hj,e⟩ := b.prev 1 (by decide) (by have := b.room;have := b.len;omega)
  rwa [show j=0 by omega] at e

lemma Handle.next (b : Handle q G 2) : G 2 1 := by
  obtain ⟨j,hj,e⟩ := b.prev 2 (by decide) b.room
  have := b.head 2 le_rfl j hj e
  rwa [show j=1 by omega] at e

lemma Handle.far (b : Handle q G 2) (hi : i < q) (lo : 2 ≤ i) : ¬ G i 0 := by
  intro e
  rcases lo.eq_or_lt with h|h
  · have := b.head i h.ge 0 (by omega) e
    omega
  have := b.tail i hi h 0 (by omega) e
  omega

/-- An ancestor chain is recovered as a set with two boundary points.
No hypothesis about degrees off this chain is needed. -/
theorem Tree.ancestors (b : Tree q G) (hi : i < q) :
    ∃ D ⊆ range q, 0 ∈ D ∧ i ∈ D ∧
      (0 < i → ∃ j ∈ D, j < i ∧ G i j) ∧
      ∀ u ∈ D, u ≠ 0 → u ≠ i → ∃ v ∈ D, ∃ w ∈ D, v < u ∧ u < w ∧ G u v ∧ G u w := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases z : i=0
    · subst i
      exact ⟨{0},singleton_subset_iff.mpr (mem_range.mpr hi),by simp⟩
    obtain ⟨j,lt,e⟩ := b.prev i (by omega) hi
    obtain ⟨D,sub,a,d,p,k⟩ := ih j lt (lt.trans hi)
    refine ⟨insert i D,insert_subset (mem_range.mpr hi) sub,mem_insert_of_mem a,
      mem_insert_self ..,fun _ => ⟨j,mem_insert_of_mem d,lt,e⟩,?_⟩
    intro u hu nz ne
    by_cases f : u=j
    · subst u
      obtain ⟨v,hv,l,g⟩ := p (by omega)
      exact ⟨_,mem_insert_of_mem hv,i,mem_insert_self ..,l,lt,g,b.sym _ _ e⟩
    obtain ⟨v,hv,w,hw,g⟩ := k u ((mem_insert.mp hu).resolve_left ne) nz f
    exact ⟨v,mem_insert_of_mem hv,w,mem_insert_of_mem hw,g⟩

lemma project (e : P.Edge G (base i) (base j)) : G i j := by
  rcases e with ⟨a,_,b,_,g,l,t⟩|⟨a,_,x,y,g,l,t⟩
  · have h : i=a := congrArg Prod.fst l
    have k : j=b := congrArg Prod.fst t
    rwa [h,k]
  have h : 0=x := (congrArg Prod.snd l).trans (second ..)
  have k : 0=y := (congrArg Prod.snd t).trans (second ..)
  exact (g.1 (h.symm.trans k)).elim

lemma inward (u v : ℕ × ℕ) (e : P.Edge G u v) (pos : 0 < u.2) (le : v.2 ≤ u.2) :
    v ∈ ({P.atArm u.1 (u.2-1),P.atArm u.1 (u.2-2)} : Finset (ℕ × ℕ)) := by
  rcases e with ⟨i,_,j,_,_,rfl,rfl⟩|⟨a,_,x,y,e,rfl,rfl⟩
  · simp [base] at pos
  rw [second] at pos
  rw [second,second] at le
  have p : (P.atArm a x).1 = a := by simp [atArm,ne_of_gt pos]
  obtain ⟨ne,i,_,s,t,h,k⟩ := e
  rw [mem_insert,mem_singleton,p,second]
  exact (show y=x-1 ∨ y=x-2 by omega).imp (congrArg _) (congrArg _)

theorem Tree.two (b : Tree P.q G) (top : P.Twin 1 0) :
    Two P.vertices (P.Edge G) := by
  classical
  constructor
  · intro T sub nt
    obtain ⟨x,hx,high⟩ := exists_max_image T Prod.snd nt
    by_cases pos : 0 < x.2
    · exact ⟨x,hx,(card_le_card (fun y hy => inward x y (mem_filter.mp hy).2 pos
        (high y (mem_filter.mp hy).1))).trans ((card_insert_le ..).trans (by simp))⟩
    have all (v) (h : v ∈ T) : v = base v.1 := Prod.ext rfl (show v.2 = 0 by have := high v h;omega)
    obtain ⟨z,hz,peak⟩ := exists_max_image T Prod.fst nt
    have small : z.1 < P.q := by
      have m := sub hz
      rcases mem_union.mp m with d|d
      · obtain ⟨i,k,rfl⟩ := mem_image.mp d
        exact mem_range.mp k
      obtain ⟨a,h,k⟩ := mem_biUnion.mp d
      obtain ⟨i,_,rfl⟩ := mem_image.mp k
      have e := congrArg Prod.snd (all _ hz)
      rw [second] at e
      change i = 0 at e
      subst i
      simpa only [atArm,if_pos rfl,base] using P.valid _ (mem_range.mp h)
    refine ⟨z,hz,le_trans (card_le_one.mpr ?_) (by decide)⟩
    intro y hy w hw
    have down (v) (h : v ∈ T.filter (P.Edge G z)) : v.1 < z.1 ∧ G z.1 v.1 := by
      obtain ⟨m,g⟩ := mem_filter.mp h
      rw [all z hz,all v m] at g
      have p := project g
      exact ⟨(peak v m).lt_of_ne (fun a => b.loop _ (a ▸ p)),p⟩
    exact Prod.ext (b.unique z.1 small _ (down _ hy).1 _ (down _ hw).1 (down _ hy).2 (down _ hw).2)
      ((congrArg Prod.snd (all y (mem_filter.mp hy).1)).trans
        (congrArg Prod.snd (all w (mem_filter.mp hw).1)).symm)
  obtain ⟨a,ha,_,_,_,_,_,s,_⟩ := top
  let f := P.atArm a
  have inj : Function.Injective f := fun i j e => by
    simpa only [f,second] using congrArg Prod.snd e
  have sub : (range 3).image f ⊆ P.vertices := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact arm_in ha (by have := mem_range.mp hi;omega)
  intro small
  obtain ⟨x,hx,u⟩ := small _ sub ⟨f 0,mem_image_of_mem _ (by decide : 0 ∈ range 3)⟩
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  have all (j) (hj : j ∈ (range 3).erase i) : P.Edge G (f i) (f j) :=
    edge_arm ha ((Cascade.targets (show 0 < P.len a by omega)).2.1
      i hi j (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm)
  have low : ((range 3).erase i).card ≤ 1 := by
    apply card_le_one.mpr
    intro y hy z hz
    exact inj (u _ (mem_image_of_mem _ (mem_of_mem_erase hy)) _
      (mem_image_of_mem _ (mem_of_mem_erase hz)) (all _ hy) (all _ hz))
  rw [card_erase_of_mem hi,card_range] at low
  omega

theorem Tree.connected (b : Tree P.q G) (ne : 1 ≤ P.q) :
    Graph.Connected (P.Edge G) P.vertices := by
  refine ⟨⟨_,base_in (i:=0) ne⟩,?_⟩
  intro T sub nt
  by_contra no
  have closed (x y) (hx : x ∈ P.vertices) (hy : y ∈ T) (e : P.Edge G x y) : x ∈ T :=
    Classical.byContradiction (fun n => no ⟨x,hx,n,y,hy,e⟩)
  have same {x y} (hx : x ∈ P.vertices) (hy : y ∈ P.vertices) (e : P.Edge G x y) :
      x ∈ T ↔ y ∈ T :=
    ⟨fun h => closed y x hy h (P.symm b.sym x y e),fun h => closed x y hx h e⟩
  have spine (i) (hi : i < P.q) : base i ∈ T ↔ base 0 ∈ T := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases z : i=0
      · rw [z]
      obtain ⟨j,jl,e⟩ := b.prev _ (by omega) hi
      exact (same (base_in hi) (base_in (jl.trans hi)) (edge_base hi (jl.trans hi) e)).trans
        (ih j jl (jl.trans hi))
  have limb (a) (ha : a < P.m) (i) (hi : i ≤ 2*P.len a) :
      P.atArm a i ∈ T ↔ base 0 ∈ T := by
    induction i with
    | zero => simpa [atArm] using spine _ (P.valid _ ha)
    | succ i ih =>
      have e : ChainRate.loose (P.len a) (i+1) i :=
        ⟨by omega,i/2,by omega,by omega,by omega,by omega⟩
      exact (same (arm_in ha hi) (arm_in ha (by omega)) (edge_arm ha e)).trans (ih (by omega))
  have every (x) (hx : x ∈ P.vertices) : x ∈ T ↔ base 0 ∈ T := by
    rcases mem_union.mp hx with h|h
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact spine _ (mem_range.mp hi)
    obtain ⟨a,ha,t⟩ := mem_biUnion.mp h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp t
    exact limb _ (mem_range.mp ha) _ (Nat.le_of_lt_succ (mem_range.mp hi))
  obtain ⟨x,hx⟩ := nt
  exact sub.2 (fun y hy => (every y hy).mpr ((every x (sub.1 hx)).mp hx))

end Rainbow.Stem
