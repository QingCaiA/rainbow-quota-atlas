import Rainbow.Register

/-!
The sample bound is linear in the list length plus one. Applying this estimate twice,
with the two coordinates reversed, will retain at least one fourth of the initial
sample.
-/

open Finset
namespace Rainbow.Ranks
open Nested
open Long (register)
variable {I V C : Type*} [DecidableEq V] [DecidableEq C]
  {E : Finset I} {x y : I → V} {S T R : Finset V} {B D : Finset C}
  {c : V → V → C} {F : V → Finset C} {r : V → ℕ} {b A d q L t σ : ℕ}

/-- After retaining half the sample, charging a cross edge to a list
of length σ+1 on its opposite endpoint costs O((σ+1)² M²). -/
def Cheap (σ : ℕ) (c : V → V → C) (E : Finset I) (x y : I → V) (M : ℕ) :=
  ∀ F : V → Finset C, (∀ v, (F v).card ≤ (σ+1)) →
    Few (E ×ˢ E) (fun z => y z.1 ≠ x z.2 ∧ c (y z.1) (x z.2) ∈ F (x z.1))
      (10000000000000*(σ+1)^2*M^2)

omit [DecidableEq V] [DecidableEq C] in
lemma Cheap.rest {G : Finset I} (h : Cheap σ c E x y L) (s : G ⊆ E) : Cheap σ c G x y L := by
  intro F size
  obtain ⟨P,p,hit⟩ := h F size
  exact ⟨P,p,fun i m => hit i (product_subset_product s s m)⟩

set_option maxHeartbeats 850000 in
lemma thin (H : Caps c S B b A) (a : MapCap E x S d) (g : MapCap E y S d)
    (inj : Set.InjOn (fun i => (x i,y i)) ↑E)
    (tp : 0 < t) (lim : S.card*A*t ≤ (d*b)^2) (bal : A*d ≤ t*(d*b))
    (size : E.card ≤ 10000000000*(σ+1)*(d*b)) :
    ∃ U ⊆ E, E.card ≤ 2*U.card ∧ Cheap σ c U x y (d*b) := by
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
    linarith only [Nat.mul_le_mul_left (σ+1) lim,
      Nat.zero_le ((d*b)^2),Nat.zero_le (σ*(d*b)^2),Nat.zero_le (σ^2*(d*b)^2)]
  refine ⟨G,gp,by omega,?_⟩
  have cnt : P.card*t ≤ E.card := by
    calc
      _ = ∑ _i ∈ P, t := by simp
      _ ≤ ∑ i ∈ P, (E.filter fun j => x j = i).card :=
        sum_le_sum fun _ hi => (mem_filter.mp hi).2.le
      _ ≤ E.card := by
        rw [sum_card_fiberwise_eq_card_filter]
        exact card_filter_le ..
  have m : P.card*(A*d) ≤ 10000000000*(σ+1)*(d*b)*(d*b) := by
    apply (Nat.mul_le_mul_left P.card bal).trans
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (cnt.trans size)
  intro F f
  apply (register H (a.rest gp) (g.rest gp) (inj.mono gp) (a.rest gp)
    (U:=P) (fun _ h => (mem_filter.mp h).2) F f).weaken
  linarith only [Nat.mul_le_mul_left (σ+1) m,
    Nat.zero_le ((σ+1)^2*(d*b)^2)]

end Rainbow.Ranks
