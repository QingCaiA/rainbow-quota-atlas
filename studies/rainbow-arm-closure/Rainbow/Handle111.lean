import Rainbow.Hull111
import Rainbow.Grow105

open Finset Filter
namespace Rainbow.ArmClosure
open Ranks Spectrum Profile
open Substitution (Exact HasPower power)
variable {P : Profile} {G : ℕ → ℕ → Prop} {r i t q : ℕ}

lemma netBase (P : Profile) (G : ℕ → ℕ → Prop) (short : P.Bounded r) :
    Network P G (range P.q) r :=
  ⟨fun a ha _ => mem_range.mpr (P.valid a ha),short,.inl .start⟩

lemma baseConnected (b : Stem.Tree q G) (ne : 1 ≤ q) : Graph.Connected G (range q) := by
  refine ⟨⟨0,mem_range.mpr ne⟩,?_⟩
  intro T sub pos
  by_contra fail
  have same {x y} (hx : x < q) (hy : y < q) (e : G x y) : x ∈ T ↔ y ∈ T := by
    constructor
    · intro h
      exact of_not_not fun no => fail ⟨_,mem_range.mpr hy,no,_,h,b.sym _ _ e⟩
    exact fun h => of_not_not fun no => fail ⟨_,mem_range.mpr hx,no,_,h,e⟩
  have path (i) (hi : i < q) : i ∈ T ↔ 0 ∈ T := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases h : i=0
      · rw [h]
      obtain ⟨v,l,e⟩ := b.prev i (by omega) hi
      exact (same hi (l.trans hi) e).trans (ih _ l (l.trans hi))
  obtain ⟨x,hx⟩ := pos
  exact sub.2 (fun y hy => (path _ (mem_range.mp hy)).mpr ((path _ (mem_range.mp (sub.1 hx))).mp hx))

theorem spread (hr : 1 ≤ r) (b : Stem.Tree P.q G) (full : P.Full 1) (cap : P.Bounded r)
    (left : LongAt P r 0) (hi : i < P.q) (pos : 0 < i) (away : ¬G i 0)
    (right : LongAt P r i) : Exact P.vertices (P.Edge G) (2*r+2) :=
  apart hr b.sym b.loop (netBase P G cap) b.forest Subset.rfl (baseConnected b (by omega))
    (fun _ h => full _ (mem_range.mp h)) (mem_range.mpr hi) (mem_range.mpr (by omega))
      pos.ne' away right left

/-- In this case only the lower direction from the single-entrance
argument is needed. There is no assumption on the number of top arms. -/
theorem tailLower (hr : 2 ≤ r) (d : Stem.Handle P.q G t)
    (cap : ∀ a < P.m, P.len a ≤ Substitution.height (range t) r (P.parent a)) :
    Forced P.vertices (P.Edge G) (2*r+1) := by
  obtain ⟨M,p,ev⟩ := Substitution.supplyVector hr (budget r P.q P.m) (Stem.reserve P.q)
  refine ⟨M,p,?_⟩
  filter_upwards [ev] with k z
  obtain ⟨x,px,b,e,sum,can,all⟩ := z
  refine ⟨size r x,?_,e,sum,can,fun c m => Stem.assemble hr px d cap (all c m)⟩
  simpa only [power,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using b

def Far (P : Profile) (r : ℕ) := ∃ a < P.m, 2 ≤ P.parent a ∧ r ≤ P.len a

/-- At least two distinct maximal arms, one at 0, with no restriction
on where any of the others are attached. -/
structure Input (P : Profile) (r : ℕ) : Prop where
  full : P.Full 1
  cap : P.Bounded r
  marked : ∃ a < P.m, ∃ b < P.m, a ≠ b ∧ P.parent a = 0 ∧ r ≤ P.len a ∧ r ≤ P.len b

lemma Input.left (h : Input P r) : LongAt P r 0 := by
  obtain ⟨a,ha,_,_,_,p,l,_⟩ := h.marked
  exact ⟨a,ha,p,l⟩

theorem near (hr : 2 ≤ r) (d : Stem.Handle P.q G 2) (h : Input P r) (no : ¬Far P r) :
    Exact P.vertices (P.Edge G) (2*r+1) := by
  have small (a) (ha : a < P.m) (lo : 2 ≤ P.parent a) : P.len a < r :=
    lt_of_not_ge fun e => no ⟨_,ha,lo,e⟩
  have lo : Forced P.vertices (P.Edge G) (2*r+1) := by
    apply tailLower hr d
    intro a ha
    simp only [Substitution.height,mem_range]
    split
    · exact h.cap _ ha
    exact Nat.le_sub_one_of_lt (small _ ha (by omega))
  apply finish (C:=16*(r:ℝ)+11) (by positivity) _ lo
  apply upperOdd hr d.sym d.loop
  obtain ⟨a,ha,b,hb,ne,p,l,u⟩ := h.marked
  by_cases z : P.parent b = 0
  · exact .inl ⟨0,a,ha,b,hb,ne,p,z,l,u⟩
  have one : P.parent b = 1 := by have := small b hb;omega
  have q := d.room
  exact .inr (.inl ⟨1,by omega,0,by omega,d.first,
    ⟨h.full _ (by omega),b,hb,one,u⟩,h.full _ (by omega),h.left⟩)

theorem far (hr : 2 ≤ r) (d : Stem.Handle P.q G 2) (h : Input P r) (yes : Far P r) :
    Exact P.vertices (P.Edge G) (2*r+2) := by
  obtain ⟨a,ha,lo,u⟩ := yes
  exact spread (by omega : 1 ≤ r) d.toTree h.full h.cap h.left (P.valid a ha)
    (by omega) (d.far (P.valid a ha) lo) ⟨a,ha,rfl,u⟩

noncomputable def index (r : ℕ) (p : Prop) : ℕ := by
  classical
  exact if p then 2*r+2 else 2*r+1

theorem handleLaw (hr : 2 ≤ r) (d : Stem.Handle P.q G 2) (h : Input P r) :
    Graph.Connected (P.Edge G) P.vertices ∧ Two P.vertices (P.Edge G) ∧
    Exact P.vertices (P.Edge G) (index r (Far P r)) := by
  have ne := d.room
  refine ⟨d.toTree.connected (by omega),d.toTree.two (h.full _ (by omega)),?_⟩
  unfold index
  split
  · exact far hr d h (by assumption)
  exact near hr d h (by assumption)

end Rainbow.ArmClosure
