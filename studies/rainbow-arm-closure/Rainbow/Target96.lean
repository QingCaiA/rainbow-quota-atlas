import Rainbow.Lock96
import Rainbow.Linear92
import Rainbow.Forest96

/-! Each vertex of the base is the common endpoint of its own arms.
Apart from these identifications, every vertex in every arm is private. -/

open Finset
namespace Rainbow.Spectrum
open ChainRate PruneRank

structure Profile where
  q : ℕ
  m : ℕ
  parent : ℕ → ℕ
  len : ℕ → ℕ
  valid : ∀ a < m, parent a < q

namespace Profile
variable {P : Profile} {G : ℕ → ℕ → Prop} {a i j r d k : ℕ}

noncomputable def base (i : ℕ) : ℕ × ℕ := (i,0)

noncomputable def atArm (P : Profile) (a x : ℕ) :=
  if x = 0 then base (P.parent a) else (a,x)

noncomputable def vertices (P : Profile) :=
  (range P.q).image base ∪
    (range P.m).biUnion fun a => (range (2*P.len a+1)).image (P.atArm a)

def Edge (P : Profile) (G : ℕ → ℕ → Prop) (u v : ℕ × ℕ) :=
  (∃ i < P.q, ∃ j < P.q, G i j ∧ u = base i ∧ v = base j) ∨
  ∃ a < P.m, ∃ x y, loose (P.len a) x y ∧ u = P.atArm a x ∧ v = P.atArm a y

def Bounded (P : Profile) (r : ℕ) := ∀ a < P.m, P.len a ≤ r

def Twin (P : Profile) (r i : ℕ) :=
  ∃ a < P.m, ∃ b < P.m, a ≠ b ∧ P.parent a = i ∧ P.parent b = i ∧
    r ≤ P.len a ∧ r ≤ P.len b

def Full (P : Profile) (r : ℕ) := ∀ i < P.q, P.Twin r i

lemma base_in (hi : i < P.q) : base i ∈ P.vertices :=
  mem_union_left _ (mem_image_of_mem _ (mem_range.mpr hi))

lemma arm_in (ha : a < P.m) {x} (hx : x ≤ 2*P.len a) : P.atArm a x ∈ P.vertices :=
  mem_union_right _ (mem_biUnion.mpr ⟨a,mem_range.mpr ha,
    mem_image_of_mem _ (mem_range.mpr (Nat.lt_succ_of_le hx))⟩)

lemma edge_base (hi : i < P.q) (hj : j < P.q) (e : G i j) : P.Edge G (base i) (base j) :=
  .inl ⟨i,hi,j,hj,e,rfl,rfl⟩

lemma edge_arm (ha : a < P.m) {x y} (e : loose (P.len a) x y) :
    P.Edge G (P.atArm a x) (P.atArm a y) := .inr ⟨a,ha,x,y,e,rfl,rfl⟩

lemma second (P : Profile) (a x) : (P.atArm a x).2 = x := by
  by_cases h : x=0 <;> simp [atArm,base,h]

lemma loop (P : Profile) (l : ∀ i, ¬ G i i) (x) : ¬ P.Edge G x x := by
  rintro (⟨i,_,j,_,e,h,t⟩|⟨a,_,u,v,e,h,t⟩)
  · have eq : i=j := congrArg Prod.fst (h.symm.trans t)
    exact l j (eq ▸ e)
  exact e.1 (by simpa only [second] using congrArg Prod.snd (h.symm.trans t))

lemma symm (P : Profile) (s : ∀ i j, G i j → G j i) (x y) (e : P.Edge G x y) :
    P.Edge G y x := by
  rcases e with ⟨i,h,j,t,g,rfl,rfl⟩|⟨a,h,u,v,g,rfl,rfl⟩
  · exact edge_base t h (s _ _ g)
  exact edge_arm h (loose_sym _ _ _ g)

lemma armTriangle (ha : a < P.m) (hj : j < P.len a) {x y z : ℕ}
    (span : 2*j ≤ x ∧ x ≤ 2*j+2 ∧ 2*j ≤ y ∧ y ≤ 2*j+2 ∧ 2*j ≤ z ∧ z ≤ 2*j+2)
    (ne : x ≠ y ∧ x ≠ z ∧ y ≠ z) :
    Triangle P.vertices (P.Edge G) (P.atArm a x) (P.atArm a y) (P.atArm a z) :=
  ⟨arm_in ha (by omega),arm_in ha (by omega),arm_in ha (by omega),
    edge_arm ha ⟨ne.1,j,hj,by omega,by omega,by omega,by omega⟩,
    edge_arm ha ⟨ne.2.1,j,hj,by omega,by omega,by omega,by omega⟩,
    edge_arm ha ⟨ne.2.2,j,hj,by omega,by omega,by omega,by omega⟩⟩

lemma firstTriangle (ha : a < P.m) (p : P.parent a = i) (h : 1 ≤ P.len a) :
    Triangle P.vertices (P.Edge G) (base i) (a,2) (a,1) := by
  simpa only [atArm,if_pos rfl,if_neg (by decide : (2:ℕ) ≠ 0),
    if_neg (by decide : (1:ℕ) ≠ 0),p] using
    armTriangle (G:=G) (x:=0) (y:=2) (z:=1) ha (j:=0) h (by decide) (by decide)

lemma Twin.hub (hr : 1 ≤ r) (t : P.Twin r i) : Hub P.vertices (P.Edge G) (base i) := by
  obtain ⟨a,ha,b,hb,ne,p,q,u,v⟩ := t
  have s := firstTriangle (G:=G) ha p (hr.trans u)
  have g := firstTriangle (G:=G) hb q (hr.trans v)
  refine ⟨s.1,?_⟩
  rintro ⟨w,_,all⟩
  have e : w.1=a := (all _ _ s).elim (fun h => congrArg Prod.fst h) (fun h => congrArg Prod.fst h)
  have f : w.1=b := (all _ _ g).elim (fun h => congrArg Prod.fst h) (fun h => congrArg Prod.fst h)
  exact ne (e.symm.trans f)

/-- At depth d we keep the centre and all joints with at least d+1
triangles remaining outward. -/
theorem Twin.survive (t : P.Twin r i) (hd : d < r) :
    Deep P.vertices (P.Edge G) d (base i) ∧
    ∀ a < P.m, P.parent a = i → ∀ j, j+d < P.len a →
      Deep P.vertices (P.Edge G) d (P.atArm a (2*j)) := by
  induction d with
  | zero =>
    have hub := t.hub (G:=G) (by omega)
    refine ⟨hub,?_⟩
    intro a ha p j h
    by_cases e : j=0
    · simpa [atArm,e,p] using hub
    exact (joint (i:=j) (by omega) h).lift (P.atArm a)
      (fun _ _ _ _ eq => by simpa only [second] using congrArg Prod.snd eq)
      (fun _ hx => arm_in ha (Nat.le_of_lt_succ (mem_range.mp hx)))
      (fun _ _ _ _ => edge_arm ha)
  | succ d ih =>
    obtain ⟨mid,arms⟩ := ih (by omega)
    have root : Deep P.vertices (P.Edge G) (d+1) (base i) := by
      obtain ⟨a,ha,b,hb,ne,p,q,u,v⟩ := t
      refine deep_step.mpr ⟨mid,(a,2),(b,2),fun eq => ne (Prod.mk.inj eq).1,
        ⟨?_,_,firstTriangle ha p (by omega)⟩,?_,_,firstTriangle hb q (by omega)⟩
      · simpa [atArm] using arms a ha p 1 (by omega)
      simpa [atArm] using arms b hb q 1 (by omega)
    refine ⟨root,?_⟩
    intro a ha p j h
    by_cases e : j=0
    · simpa [atArm,e,p] using root
    refine deep_step.mpr ⟨arms a ha p j (by omega),P.atArm a (2*(j-1)),P.atArm a (2*(j+1)),?_,
      ⟨arms a ha p _ (by omega),P.atArm a (2*j-1),
        armTriangle ha (j:=j-1) (by omega) (by omega) (by omega)⟩,
      arms a ha p _ (by omega),P.atArm a (2*j+1),armTriangle ha (j:=j) (by omega) (by omega) (by omega)⟩
    intro eq
    have := congrArg Prod.snd eq
    simp only [second] at this
    omega

theorem deep_conflict (hr : 1 ≤ r) (t : P.Full r) (two : ¬ FewEdges (range P.q) G) :
    ¬ FewEdges (deepSet P.vertices (P.Edge G) (r-1)) (P.Edge G) := by
  intro one
  apply two
  have d (i) (hi : i ∈ range P.q) : base i ∈ deepSet P.vertices (P.Edge G) (r-1) :=
    mem_deep.mpr ((t i (mem_range.mp hi)).survive (by omega)).1
  intro x hx y hy e u hu v hv g
  have z := one _ (d _ hx) _ (d _ hy) (edge_base (mem_range.mp hx) (mem_range.mp hy) e)
    _ (d _ hu) _ (d _ hv) (edge_base (mem_range.mp hu) (mem_range.mp hv) g)
  simpa [base] using z

theorem cyclic (hr : 1 ≤ r) (t : P.Full r) (l : ∀ i, ¬ G i i)
    (bad : ¬ Forest (range P.q) G) : Linear P.vertices (P.Edge G) := by
  apply HubCore.linear _ (P.loop l)
  unfold Forest at bad
  push_neg at bad
  obtain ⟨A,sub,ne,large⟩ := bad
  refine ⟨A.image base,ne.image _,?_⟩
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨u,hu,v,hv,e,g,d⟩ := large i hi
  have m (j) (hj : j ∈ A) := mem_range.mp (sub hj)
  exact ⟨(t _ (m i hi)).hub hr,_,mem_image_of_mem base hu,_,mem_image_of_mem base hv,
    fun eq => d (congrArg Prod.fst eq),edge_base (m _ hi) (m _ hu) e,edge_base (m _ hi) (m _ hv) g⟩

end Profile
end Rainbow.Spectrum
