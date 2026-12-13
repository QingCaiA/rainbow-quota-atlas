import Rainbow.Laws96

/-! A heterogeneous version of the packing and labelling argument of
Pack96 and Join96. The host reserves depend on the parent. -/
open Finset
namespace Rainbow.Substitution
open Long Ranks Ranks.EvenScale ChainRate Spectrum Spectrum.Profile
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S : Finset V} {c : V → V → C} {P : Profile} {G : ℕ → ℕ → Prop}
  {r : ℕ}

theorem varied {A : Finset V} {B : Finset C} {m L : ℕ} {root : ℕ → V} {d : ℕ → ℕ}
    (short : ∀ i < m, d i ≤ r) (sa : ∀ i < m, root i ∈ A)
    (ok : ∀ i < m, Supply c S (root i) (d i) L)
    (room : A.card + B.card + m*(3*r+1) ≤ L) :
    ∃ (T : ℕ → Finset V) (P : ℕ → Finset C),
      (∀ i < m, Disjoint (T i) A ∧ Disjoint (P i) B) ∧
      (∀ i < m, ∃ w X, Run c S (d i) (root i) w X (P i) ∧ T i = X.erase (root i)) ∧
      (∀ i < m, ∀ j < m, i ≠ j → Disjoint (T i) (T j)) ∧
      (∀ i < m, ∀ j < m, i ≠ j → Disjoint (P i) (P j)) := by
  induction m with
  | zero => exact ⟨fun _ => ∅,fun _ => ∅,by simp⟩
  | succ m ih =>
    rw [Nat.succ_mul] at room
    obtain ⟨T,P,clear,runs,vertices,colours⟩ := ih
      (fun i hi => short i (by omega)) (fun i hi => sa i (by omega)) (fun i hi => ok i (by omega)) (by omega)
    let U := (range m).biUnion T
    let F := (range m).biUnion P
    have lim (i) (hi : i ∈ range m) : (T i).card ≤ 3*r+1 ∧ (P i).card ≤ 3*r+1 := by
      obtain ⟨_,_,p,e⟩ := runs i (mem_range.mp hi)
      rw [e]
      have count := p.count
      have limi := short i (Nat.lt_succ_of_lt (mem_range.mp hi))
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

set_option maxHeartbeats 1600000 in
theorem attach {d : ℕ → ℕ} (sc : ∀ u v, c u v = c v u) (bounded : ∀ a < P.m, P.len a ≤ d (P.parent a))
    (short : ∀ i < P.q, d i ≤ r)
    (fit : ∃ f : ℕ → V, (∀ i ∈ range P.q, f i ∈ EvenScale.centres c S (d i) (budget r P.q P.m)) ∧
      Set.InjOn f ↑(range P.q) ∧ PruneRank.Colours c (range P.q) G f) :
    Graph.Copy c P.vertices (P.Edge G) := by
  obtain ⟨f,loc,inj,rain⟩ := fit
  let A := (range P.q).image f
  let B := (A ×ˢ A).image fun p => c p.1 p.2
  have mem (i) (hi : i < P.q) : f i ∈ A := mem_image_of_mem _ (mem_range.mpr hi)
  have use (i j) (hi : i < P.q) (hj : j < P.q) : c (f i) (f j) ∈ B :=
    mem_image.mpr ⟨(f i,f j),mem_product.mpr ⟨mem i hi,mem j hj⟩,rfl⟩
  have small : A.card ≤ P.q := card_image_le.trans (card_range _).le
  have cost : B.card ≤ P.q*P.q := card_image_le.trans
    ((card_product _ _).le.trans (Nat.mul_le_mul small small))
  obtain ⟨T,Q,clear,runs,vs,cs⟩ := varied (r:=r) (d:=fun i => d (P.parent i)) (A:=A) (B:=B) (m:=P.m)
    (root:=fun i => f (P.parent i))
    (fun i hi => short _ (P.valid i hi))
    (fun i hi => mem _ (P.valid i hi))
    (fun i hi => (mem_centres.mp (loc _ (mem_range.mpr (P.valid i hi)))).2)
    (by unfold budget;omega)
  have labels (a) : ∃ g, a < P.m → Arm c g (f (P.parent a)) (P.len a) (T a) (Q a) := by
    by_cases h : a < P.m
    · obtain ⟨_,_,u,e⟩ := runs a h
      obtain ⟨g,good⟩ := lab sc u (bounded a h)
      exact ⟨g,fun _ => by rw [e];exact good⟩
    exact ⟨f,fun e => (h e).elim⟩
  choose g good using labels
  let F := fun u : ℕ × ℕ => if u.2=0 then f u.1 else g u.1 u.2
  have baseF (i) : F (base i) = f i := by simp [F,Profile.base]
  have armF (a) (ha : a < P.m) (x) : F (P.atArm a x) = g a x := by
    by_cases h : x=0
    · simp [h,atArm,baseF,(good a ha).1]
    simp [atArm,h,F]
  have inside (a x) (h : x≠0 ∧ a < P.m ∧ x ≤ 2*P.len a) : F (a,x) ∈ T a := by
    simpa [F,h.1] using (good a h.2.1).2.1 x h.2.2 h.1
  refine ⟨F,?_,?_⟩
  · rintro ⟨i,x⟩ hi ⟨j,y⟩ hj e
    rcases member hi with ⟨rfl,h⟩|h <;> rcases member hj with ⟨rfl,k⟩|k
    · have t : f i = f j := e
      exact Prod.ext (inj (mem_range.mpr h) (mem_range.mpr k) t) rfl
    · exact (disjoint_left.mp (clear j k.2.1).1 (inside _ _ k)
        (show F (j,y) ∈ A by rw [← e];exact mem i h)).elim
    · exact (disjoint_left.mp (clear i h.2.1).1 (inside _ _ h)
        (show F (i,x) ∈ A by rw [e];exact mem j k)).elim
    have ij : i=j := by
      apply Classical.byContradiction
      intro diff
      exact disjoint_left.mp (vs i h.2.1 j k.2.1 diff) (inside _ _ h) (e.symm ▸ inside _ _ k)
    subst j
    simp only [F,if_neg h.1,if_neg k.1] at e
    exact Prod.ext rfl ((good i h.2.1).2.2.1 x h.2.2 y k.2.2 e)
  intro u _ v _ a w _ z _ b e
  rcases a with ⟨i,hi,j,hj,d,rfl,rfl⟩|⟨i,hi,x,y,d,rfl,rfl⟩ <;>
    rcases b with ⟨s,hs,t,ht,l,rfl,rfl⟩|⟨s,hs,p,q,l,rfl,rfl⟩
  · simp only [baseF] at e
    rcases rain _ (mem_range.mpr hi) _ (mem_range.mpr hj) d
      _ (mem_range.mpr hs) _ (mem_range.mpr ht) l e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
  · rw [baseF,baseF,armF s hs,armF s hs] at e
    exact (disjoint_left.mp (clear s hs).2 ((good s hs).2.2.2.1 _ _ l)
      (e ▸ use i j hi hj)).elim
  · rw [baseF,baseF,armF i hi,armF i hi] at e
    exact (disjoint_left.mp (clear i hi).2 ((good i hi).2.2.2.1 _ _ d)
      (e.symm ▸ use s t hs ht)).elim
  rw [armF i hi,armF i hi,armF s hs,armF s hs] at e
  have eq : i=s := by
    apply Classical.byContradiction
    intro diff
    exact disjoint_left.mp (cs i hi s hs diff) ((good i hi).2.2.2.1 _ _ d)
      (e.symm ▸ (good s hs).2.2.2.1 _ _ l)
  subst s
  rcases (good i hi).2.2.2.2 _ _ d _ _ l e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp

end Rainbow.Substitution
