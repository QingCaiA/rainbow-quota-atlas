import Rainbow.Join96
import Rainbow.Targets

open Finset
namespace Rainbow.Spectrum
open ChainRate Profile

/-- A simple path on the initial interval. -/
def line (i j : ℕ) := i+1=j ∨ j+1=i

lemma line_sym (i j) (e : line i j) : line j i := e.symm

lemma line_loop (i) : ¬ line i i := by unfold line;omega

lemma line_tree (q : ℕ) : Forest (range q) line := by
  intro T _ ne
  refine ⟨T.max' ne,max'_mem ..,?_⟩
  intro y hy z hz a b
  have := le_max' T y hy
  have := le_max' T z hz
  unfold line at *
  omega

lemma line_many : ¬ FewEdges (range 3) line := by
  intro h
  have := h 0 (by decide) 1 (by decide) (.inl rfl) 1 (by decide) 2 (by decide) (.inl rfl)
  omega

lemma line_few : FewEdges (range 2) line := by
  simp only [FewEdges,mem_range,line]
  intros
  omega

def Two (X : Finset (ℕ × ℕ)) (G : ℕ × ℕ → ℕ × ℕ → Prop) : Prop := by
  classical
  exact (∀ T ⊆ X, T.Nonempty → ∃ x ∈ T, (T.filter (G x)).card ≤ 2) ∧ ¬ Forest X G

namespace Profile
variable {P : Profile} {r : ℕ}

lemma base_adj {i j} (g : P.Edge line (base i) (base j)) : line i j := by
  rcases g with ⟨a,_,b,_,e,l,t⟩|⟨a,_,x,y,e,l,t⟩
  · have h : i=a := congrArg Prod.fst l
    have k : j=b := congrArg Prod.fst t
    rwa [h,k]
  have h : 0=x := (congrArg Prod.snd l).trans (second ..)
  have k : 0=y := (congrArg Prod.snd t).trans (second ..)
  exact (e.1 (h.symm.trans k)).elim

lemma inward (P : Profile) (u v : ℕ × ℕ) (e : P.Edge line u v) (pos : 0 < u.2) (le : v.2 ≤ u.2) :
    v ∈ ({P.atArm u.1 (u.2-1),P.atArm u.1 (u.2-2)} : Finset (ℕ × ℕ)) := by
  rcases e with ⟨i,_,j,_,_,rfl,rfl⟩|⟨a,_,x,y,e,rfl,rfl⟩
  · simp [base] at pos
  rw [second] at pos
  rw [second,second] at le
  have p : (P.atArm a x).1 = a := by simp [atArm,ne_of_gt pos]
  obtain ⟨ne,i,_,s,t,h,k⟩ := e
  rw [mem_insert,mem_singleton,p,second]
  exact (show y=x-1 ∨ y=x-2 by omega).imp (congrArg _) (congrArg _)

lemma two (ne : 1 ≤ P.q) (hr : 1 ≤ r) (full : P.Full r) :
    Two P.vertices (P.Edge line) := by
  classical
  constructor
  · intro T _ nt
    obtain ⟨x,hx,top⟩ := exists_max_image T Prod.snd nt
    by_cases pos : 0 < x.2
    · exact ⟨x,hx,(card_le_card (fun y hy => P.inward x y (mem_filter.mp hy).2 pos
        (top y (mem_filter.mp hy).1))).trans ((card_insert_le ..).trans (by simp))⟩
    have all (v) (h : v ∈ T) : v = base v.1 := Prod.ext rfl (show v.2 = 0 by have := top v h;omega)
    obtain ⟨z,hz,high⟩ := exists_max_image T Prod.fst nt
    refine ⟨z,hz,le_trans (card_le_one.mpr ?_) (by decide)⟩
    intro y hy w hw
    have down (v) (h : v ∈ T.filter (P.Edge line z)) : v.1+1=z.1 := by
      obtain ⟨m,g⟩ := mem_filter.mp h
      rw [all z hz,all v m] at g
      have := base_adj g
      have := high v m
      unfold line at *
      omega
    exact Prod.ext (Nat.add_right_cancel ((down _ hy).trans (down _ hw).symm))
      ((congrArg Prod.snd (all y (mem_filter.mp hy).1)).trans
        (congrArg Prod.snd (all w (mem_filter.mp hw).1)).symm)
  obtain ⟨a,ha,_,_,_,_,_,s,_⟩ := full 0 ne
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
  have all (j) (hj : j ∈ (range 3).erase i) : P.Edge line (f i) (f j) :=
    edge_arm ha ((Cascade.targets (show 0 < P.len a by omega)).2.1
      i hi j (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm)
  have low : ((range 3).erase i).card ≤ 1 := by
    apply card_le_one.mpr
    intro y hy z hz
    exact inj (u _ (mem_image_of_mem _ (mem_of_mem_erase hy)) _
      (mem_image_of_mem _ (mem_of_mem_erase hz)) (all _ hy) (all _ hz))
  rw [card_erase_of_mem hi,card_range] at low
  omega

theorem connected (ne : 1 ≤ P.q) : Graph.Connected (P.Edge line) P.vertices := by
  refine ⟨⟨_,base_in (i:=0) ne⟩,?_⟩
  intro T sub nt
  by_contra no
  have closed (x y) (hx : x ∈ P.vertices) (hy : y ∈ T) (e : P.Edge line x y) : x ∈ T :=
    Classical.byContradiction (fun n => no ⟨x,hx,n,y,hy,e⟩)
  have same {x y} (hx : x ∈ P.vertices) (hy : y ∈ P.vertices) (e : P.Edge line x y) :
      x ∈ T ↔ y ∈ T :=
    ⟨fun h => closed y x hy h (P.symm line_sym x y e),fun h => closed x y hx h e⟩
  have spine (i) (hi : i < P.q) : base i ∈ T ↔ base 0 ∈ T := by
    induction i with
    | zero => rfl
    | succ i ih =>
      exact (same (base_in hi) (base_in (by omega : i < P.q))
        (edge_base hi (by omega) (.inr rfl))).trans (ih (by omega))
  have limb (a) (ha : a < P.m) (i) (hi : i ≤ 2*P.len a) :
      P.atArm a i ∈ T ↔ base 0 ∈ T := by
    induction i with
    | zero => simpa [atArm] using spine _ (P.valid _ ha)
    | succ i ih =>
      have e : loose (P.len a) (i+1) i :=
        ⟨by omega,i/2,by omega,by omega,by omega,by omega,by omega⟩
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

end Profile

/-- Two arms per vertex, all equally long. -/
noncomputable def exampleGraph (q r : ℕ) : Profile :=
  ⟨q,2*q,fun a => a/2,fun _ => r,by intro a h;change a/2 < q;omega⟩

lemma example_full (q r : ℕ) : (exampleGraph q r).Full r := by
  intro i hi
  change i < q at hi
  exact ⟨2*i,show 2*i < 2*q by omega,2*i+1,show 2*i+1 < 2*q by omega,by omega,
    show 2*i/2=i by omega,show (2*i+1)/2=i by omega,le_rfl,le_rfl⟩

lemma example_bounded (q r : ℕ) : (exampleGraph q r).Bounded r := fun _ _ => le_rfl

end Rainbow.Spectrum
