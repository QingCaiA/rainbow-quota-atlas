import Rainbow.Conflict

open Finset
namespace Rainbow.Long
open Nested
variable {I V C : Type*} [DecidableEq V] [DecidableEq C]
  {E : Finset I} {x y : I → V} {S T R : Finset V} {B D : Finset C}
  {c : V → V → C} {F : V → Finset C} {r : V → ℕ} {b A d q L t : ℕ}

variable {J : Type*} {G : Finset J} {w : J → V}
lemma register {U : Finset V} (H : Caps c S B b A) (_a : MapCap E x S d) (g : MapCap E y S d)
    (inj : Set.InjOn (fun i => (x i,y i)) ↑E) (h : MapCap G w S t) (subU : ∀ i ∈ E, x i ∈ U)
    (F : V → Finset C) (size : ∀ v, (F v).card ≤ q) :
    Few (E ×ˢ G) (fun z => y z.1 ≠ w z.2 ∧ c (y z.1) (w z.2) ∈ F (x z.1))
      (U.card*(q*(2*A)*t)) := by
  classical
  let T := (E ×ˢ G).filter fun z => y z.1 ≠ w z.2 ∧ c (y z.1) (w z.2) ∈ F (x z.1)
  have sub : (T : Set (I × J)).MapsTo (fun z => x z.1) U :=
    fun _ p => subU _ (mem_product.mp (mem_filter.mp p).1).1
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
  apply le_trans _ (Nat.mul_le_mul_right t cap)
  change W.card ≤ P.card*t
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


def Cheap (c : V → V → C) (E : Finset I) (x y : I → V) (M : ℕ) :=
  ∀ F : V → Finset C, (∀ v, (F v).card ≤ 101) →
    Few (E ×ˢ E) (fun z => y z.1 ≠ x z.2 ∧ c (y z.1) (x z.2) ∈ F (x z.1))
      (10000000000000*M^2)

omit [DecidableEq V] [DecidableEq C] in
lemma Cheap.rest {G : Finset I} (h : Cheap c E x y L) (s : G ⊆ E) : Cheap c G x y L := by
  intro F size
  obtain ⟨P,p,hit⟩ := h F size
  exact ⟨P,p,fun i m => hit i (product_subset_product s s m)⟩

lemma thin (H : Caps c S B b A) (a : MapCap E x S d) (g : MapCap E y S d)
    (inj : Set.InjOn (fun i => (x i,y i)) ↑E)
    (tp : 0 < t) (lim : S.card*A*t ≤ (d*b)^2) (bal : A*d ≤ t*(d*b))
    (size : E.card ≤ 10000000000*(d*b)) :
    ∃ U ⊆ E, E.card ≤ 2*U.card ∧ Cheap c U x y (d*b) := by
  classical
  let P := S.filter fun v => t < (E.filter fun i => x i = v).card
  let G := E.filter fun i => x i ∈ P
  let L := E \ G
  have gp : G ⊆ E := filter_subset _ _
  have lp : L ⊆ E := sdiff_subset
  have tot : L.card + G.card = E.card := card_sdiff_add_card_eq_card gp
  by_cases small : E.card ≤ 2*L.card
  · refine ⟨L,lp,small,?_⟩
    have cap : MapCap L x S t := by
      refine ⟨(a.rest lp).sub,fun v => ?_⟩
      by_contra! bad
      obtain ⟨i,hi⟩ := card_pos.mp (tp.trans bad)
      obtain ⟨h,e⟩ := mem_filter.mp hi
      exact (mem_sdiff.mp h).2 (mem_filter.mpr ⟨lp h,mem_filter.mpr ⟨a.sub _ (lp h),by
        rw [e];exact bad.trans_le (card_le_card (filter_subset_filter _ lp))⟩⟩)
    intro F f
    apply (register H (a.rest lp) (g.rest lp) (inj.mono lp) cap cap.sub F f).weaken
    linarith only [lim,Nat.zero_le ((d*b)^2)]
  refine ⟨G,gp,by omega,?_⟩
  have cnt : P.card*t ≤ E.card := by
    calc
      _ = ∑ _i ∈ P, t := by simp
      _ ≤ ∑ i ∈ P, (E.filter fun j => x j = i).card :=
        sum_le_sum fun _ hi => (mem_filter.mp hi).2.le
      _ ≤ E.card := by
        rw [sum_card_fiberwise_eq_card_filter]
        exact card_filter_le .. 
  have m : P.card*(A*d) ≤ 10000000000*(d*b)*(d*b) := by
    apply (Nat.mul_le_mul_left P.card bal).trans
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (cnt.trans size)
  intro F f
  apply (register H (a.rest gp) (g.rest gp) (inj.mono gp) (a.rest gp)
    (U:=P) (fun _ h => (mem_filter.mp h).2) F f).weaken
  linarith only [m,Nat.zero_le ((d*b)^2)]

def Gate (c : V → V → C) (S : Finset V) (r : V → ℕ) (F : V → Finset C) :=
  ∀ u ∈ S, ∀ v ∈ S, ∀ z ∈ S, r u ≤ r v →
    Blade c S u (v,z) → c u v ∈ F u ∨ c u z ∈ F u ∨ c v z ∈ F u

omit [DecidableEq V] [DecidableEq C] in
lemma Gate.eq (h : Gate c S r F) {u v z : V}
    (hu : u ∈ S) (hv : v ∈ S) (hz : z ∈ S) (p : r u ≤ r v)
    (a : c u v ∉ F u) (e : c u z ∉ F u) (i : c v z ∉ F u)
    (uv : u ≠ v) (uz : u ≠ z) (vz : v ≠ z) (f : c u v ≠ c v z)
    (g : c u z ≠ c v z) : c u v = c u z := by
  by_contra n
  exact i (((h u hu v hv z hz p ⟨hv,hz,uv,uz,vz,n,f,g⟩).resolve_left a).resolve_left e)

end Rainbow.Long
