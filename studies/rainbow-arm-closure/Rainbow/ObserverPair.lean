import Rainbow.Cost
import Rainbow.Windmill
open Finset
namespace Rainbow.Nested
variable {I J V C : Type*} [DecidableEq V] [DecidableEq C]
  {E : Finset I} {G : Finset J} {x y : I → V} {w : J → V}
  {S R : Finset V} {B : Finset C} {c : V → V → C} {b A d q L : ℕ}

lemma charge (H : Caps c S B b A) (a : MapCap E x S d) (g : MapCap E y S d)
    (inj : Set.InjOn (fun i => (x i,y i)) ↑E) (h : MapCap G w S d)
    (F : V → Finset C) (size : ∀ v, (F v).card ≤ q) :
    Few (E ×ˢ G) (fun z => y z.1 ≠ w z.2 ∧ c (y z.1) (w z.2) ∈ F (x z.1))
      (S.card*(q*(2*A)*d)) := by
  classical
  let T := (E ×ˢ G).filter fun z => y z.1 ≠ w z.2 ∧ c (y z.1) (w z.2) ∈ F (x z.1)
  have sub : (T : Set (I × J)).MapsTo (fun z => x z.1) S :=
    fun _ p => a.sub _ (mem_product.mp (mem_filter.mp p).1).1
  refine ⟨T,?_,fun _ e p => mem_filter.mpr ⟨e,p⟩⟩
  rw [card_eq_sum_card_fiberwise sub,← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro u _
  let W := T.filter fun z => x z.1 = u
  let P := pairs c S (F u)
  have map : (W : Set (I × J)).MapsTo (fun z => (y z.1,w z.2)) P := by
    intro z hz
    obtain ⟨zt,r⟩ := mem_filter.mp hz
    obtain ⟨s,ne,i⟩ := mem_filter.mp zt
    obtain ⟨e,j⟩ := mem_product.mp s
    exact mem_pairs.mpr ⟨g.sub _ e,h.sub _ j,ne,r ▸ i⟩
  have cap : P.card ≤ q*(2*A) :=
    (mass_bound c S (F u) A (fun i _ => H.all i)).trans (Nat.mul_le_mul_right _ (size u))
  apply le_trans _ (Nat.mul_le_mul_right d cap)
  change W.card ≤ P.card*d
  rw [card_eq_sum_card_fiberwise map,← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro p _
  apply le_trans _ (h.cap p.2)
  apply card_le_card_of_injOn Prod.snd
  · intro z hz
    obtain ⟨m,l⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨(mem_product.mp (mem_filter.mp (mem_filter.mp m).1).1).2,(Prod.mk.inj l).2⟩
  intro z hz s hs e
  obtain ⟨m,l⟩ := mem_filter.mp hz
  obtain ⟨n,r⟩ := mem_filter.mp hs
  exact Prod.ext (inj (mem_product.mp (mem_filter.mp (mem_filter.mp m).1).1).1
    (mem_product.mp (mem_filter.mp (mem_filter.mp n).1).1).1
    (Prod.ext ((mem_filter.mp m).2.trans (mem_filter.mp n).2.symm)
      (congrArg Prod.fst (l.trans r.symm)))) e

/-- A local list is required to hit only triangles having a prescribed
other endpoint in R. A centre outside R covers every triangle. -/
def Walls (c : V → V → C) (S R : Finset V) (F : V → Finset C) :=
  ∀ u ∈ S, ∀ v ∈ S, ∀ z ∈ S, (u ∉ R ∨ v ∈ R ∨ z ∈ R) →
    Blade c S u (v,z) → c u v ∈ F u ∨ c u z ∈ F u ∨ c v z ∈ F u

omit [DecidableEq V] [DecidableEq C] in
lemma Walls.eq {F : V → Finset C} (h : Walls c S R F) {u v z : V}
    (hu : u ∈ S) (hv : v ∈ S) (hz : z ∈ S) (r : u ∉ R ∨ v ∈ R ∨ z ∈ R)
    (a : c u v ∉ F u) (e : c u z ∉ F u) (i : c v z ∉ F u)
    (uv : u ≠ v) (uz : u ≠ z) (vz : v ≠ z) (f : c u v ≠ c v z)
    (g : c u z ≠ c v z) : c u v = c u z := by
  by_contra n
  exact i (((h u hu v hv z hz r ⟨hv,hz,uv,uz,vz,n,f,g⟩).resolve_left a).resolve_left e)

lemma byRow {P : I × I → Prop} (cost : Few (E ×ˢ E) P (L*L)) (large : L < E.card) :
    ∃ i ∈ E, Few E (fun j => P (i,j)) L := by
  classical
  obtain ⟨T,ht,cov⟩ := cost
  by_contra! bad
  have h (i) (hi : i ∈ E) : L < (E.filter fun j => (i,j) ∈ T).card := by
    by_contra! no
    exact bad i hi ⟨_,no,fun j hj p => mem_filter.mpr ⟨hj,cov _ (mem_product.mpr ⟨hi,hj⟩) p⟩⟩
  have s := sum_le_sum (s:=E) fun i hi => (h i hi).le
  rw [sum_const,smul_eq_mul] at s
  have le : (∑ i ∈ E, (E.filter fun j => (i,j) ∈ T).card) ≤ T.card := by
    have a : ((E ×ˢ E).filter fun p => p ∈ T) ⊆ T := fun _ e => (mem_filter.mp e).2
    simpa only [card_filter,sum_product] using card_le_card a
  by_cases pos : L=0
  · subst L
    obtain ⟨i,hi⟩ := card_pos.mp large
    linarith [h i hi,single_le_sum (f:=fun i => (E.filter fun j => (i,j) ∈ T).card)
      (fun _ _ => Nat.zero_le _) hi]
  exact (not_lt_of_ge (s.trans (le.trans ht))) (Nat.mul_lt_mul_of_pos_right large (by omega))

lemma Few.weaken {P : I → Prop} {m n : ℕ} (f : Few E P m) (l : m ≤ n) : Few E P n := by
  obtain ⟨T,t,h⟩ := f
  exact ⟨T,t.trans l,h⟩
end Rainbow.Nested
