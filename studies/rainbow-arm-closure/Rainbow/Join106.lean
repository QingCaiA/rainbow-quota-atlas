import Rainbow.Ready106

open Finset
namespace Rainbow.Crossing
open Nested
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {c : V → V → C} {S T U : Finset V} {B F : Finset C}
  {E : Finset (V × V)} {d b A h N : ℕ} {v w : V}

def Compatible (c : V → V → C) (F : Finset C) (v w : V) (e f : V × V) :=
  e.2 ≠ f.2 ∧ c e.2 f.2 ∉ F ∧ c e.2 f.2 ≠ c v e.1 ∧ c e.2 f.2 ≠ c e.1 e.2 ∧
    c e.2 f.2 ≠ c w f.1 ∧ c e.2 f.2 ≠ c f.1 f.2

namespace Sample
variable (s : Sample c S T B E b A d N h)
include s

lemma missing (v : V) :
    Few (E ×ˢ E) (fun z => c v z.1.1 ∉ frequent c E N z.1.2 ∧
      (z.1.2 = z.2.2 ∨ c z.1.2 z.2.2 = c v z.1.1 ∨ c z.1.2 z.2.2 = c z.1.1 z.1.2))
      (E.card*(3*N)) := by
  apply rows
  intro e he
  by_cases t : c v e.1 ∈ frequent c E N e.2
  · exact ⟨∅,by simp,fun _ _ p => (p.1 t).elim⟩
  have l : Few E (fun i => c e.2 i.2 = c v e.1) N :=
    ⟨_,sample_rare t,fun _ a g => mem_filter.mpr ⟨a,g⟩⟩
  apply (((s.joint s.snd e.2).add (l.add (s.echo s.snd he (s.snd.sub _ he)))).weaken
    (show N+(N+N) ≤ 3*N by omega)).imp
  intro z _ p
  by_cases a : e.2 = z.2
  · exact .inl a.symm
  exact .inr ((p.2.resolve_left a).imp_right fun m => ⟨a,m⟩)

lemma middle (hf : F.card ≤ h) (v w : V) :
    Few (E ×ˢ E) (fun z => c v z.1.1 ∉ frequent c E N z.1.2 ∧
      c w z.2.1 ∉ frequent c E N z.2.2 ∧ ¬ Compatible c F v w z.1 z.2)
      (7000*(N*N)) := by
  apply (((s.missing v).add ((s.missing w).swap.add (s.cross hf))).weaken
    (show E.card*(3*N)+(E.card*(3*N)+2*N*N) ≤ 7000*(N*N) by
      rw [s.size];linarith only [Nat.zero_le (N*N)])).imp
  rintro ⟨e,f⟩ _ ⟨a,b,no⟩
  by_contra fail
  simp only [not_or] at fail
  have le := fun p => fail.1 ⟨a,p⟩
  have ri := fun p => fail.2.1 ⟨b,p⟩
  have ne : e.2 ≠ f.2 := fun g => le (.inl g)
  exact no ⟨ne,fun g => fail.2.2 ⟨ne,g⟩,fun g => le (.inr (.inl g)),fun g => le (.inr (.inr g)),
    fun g => ri (.inr (.inl ((s.cap.sym ..).trans g))),
    fun g => ri (.inr (.inr ((s.cap.sym ..).trans g)))⟩

set_option maxHeartbeats 1100000 in
theorem choose (a : Ready c E N h v) (b' : Ready c E N h w)
    (u : U.card+4 ≤ h) (f : F.card+2 ≤ h) :
    ∃ e ∈ E, ∃ z ∈ E, Leg c E N v (insert v (insert w U)) F e ∧
      Leg c E N w (insert e.1 (insert e.2 (insert v (insert w U))))
        (insert (c v e.1) (insert (c e.1 e.2) F)) z ∧ Compatible c F v w e z := by
  classical
  let Y := insert v (insert w U)
  let P := legs c E N v Y F
  have small : Y.card+2 ≤ h := by
    have t := card_insert_le w U
    unfold Y;have := card_insert_le v (insert w U);omega
  have big : 100*N < P.card := a Y F (by omega) (by omega)
  obtain ⟨R,k,hit⟩ := s.middle (F:=F) (by omega) v w
  by_contra! bad
  have high (e) (he : e ∈ P) : 100*N ≤ (E.filter fun z => (e,z) ∈ R).card := by
    obtain ⟨ee,l⟩ := leg_mem.mp he
    have us : (insert e.1 (insert e.2 Y)).card ≤ h := by
      have := card_insert_le e.2 Y
      have := card_insert_le e.1 (insert e.2 Y)
      omega
    have fs : (insert (c v e.1) (insert (c e.1 e.2) F)).card ≤ h := by
      have := card_insert_le (c e.1 e.2) F
      have := card_insert_le (c v e.1) (insert (c e.1 e.2) F)
      omega
    apply (b' _ _ us fs).le.trans
    apply card_le_card
    intro z hz
    obtain ⟨ze,t⟩ := leg_mem.mp hz
    exact mem_filter.mpr ⟨ze,hit _ (mem_product.mpr ⟨ee,ze⟩)
      ⟨l.2.2.2.2.2.2.2,t.2.2.2.2.2.2.2,bad _ ee _ ze l t⟩⟩
  have sum := sum_le_sum high
  rw [sum_const,smul_eq_mul] at sum
  have bd : (∑ e ∈ P, (E.filter fun z => (e,z) ∈ R).card) ≤ R.card := by
    have sub : ((P ×ˢ E).filter fun z => z ∈ R) ⊆ R := fun _ g => (mem_filter.mp g).2
    simpa only [card_filter,sum_product] using card_le_card sub
  linarith only [sum,bd,k,Nat.mul_lt_mul_of_pos_right big s.pos,Nat.zero_le (N*N)]

end Sample
end Rainbow.Crossing
