import Rainbow.Sample106

open Finset
namespace Rainbow.Crossing
open Nested
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {c : V → V → C} {S T U : Finset V} {B F : Finset C}
  {E : Finset (V × V)} {d b A h N : ℕ} {v w : V}

noncomputable def hubs (c : V → V → C) (T : Finset V) (E : Finset (V × V)) (N h : ℕ) := by
  classical
  exact T.filter (Ready c E N h)

omit [DecidableEq V] in
lemma mem_hubs : v ∈ hubs c T E N h ↔ v ∈ T ∧ Ready c E N h v := by
  classical
  exact mem_filter

namespace Sample
variable (s : Sample c S T B E b A d N h)
include s

lemma blocked (small : (hubs c T E N h).card*d ≤ N) :
    ∃ (F : V → Finset C), (∀ x, (F x).card ≤ h) ∧
      Few (E ×ˢ E) (fun z => z.1.1 ≠ z.2.1 ∧ c z.1.1 z.2.1 ∉ F z.1.1)
        (110000*(N*N)) := by
  classical
  have sel (x : V) : ∃ (U : Finset V) (F : Finset C), U.card ≤ h ∧ F.card ≤ h ∧
      (¬Ready c E N h x → (legs c E N x U F).card ≤ 100*N) := by
    by_cases a : Ready c E N h x
    · exact ⟨∅,∅,by simp,by simp,fun b => (b a).elim⟩
    unfold Ready at a
    push_neg at a
    obtain ⟨U,F,u,f,t⟩ := a
    exact ⟨U,F,u,f,fun _ => t⟩
  choose U F us fs fail using sel
  refine ⟨F,fs,?_⟩
  have bad : Few (E ×ˢ E) (fun z => z.2.1 ∈ hubs c T E N h) (E.card*N) :=
    by
      apply rows
      intro _ _
      refine ⟨(hubs c T E N h).biUnion fun v => E.filter fun j => j.1=v,
        (card_biUnion_le_card_mul _ _ d (fun v _ => s.fst.cap v)).trans small,?_⟩
      exact fun _ he m => mem_biUnion.mpr ⟨_,m,mem_filter.mpr ⟨he,rfl⟩⟩
  have back : Few (E ×ˢ E) (fun z => z.1.1 ≠ z.2.1 ∧ c z.1.1 z.2.1 = c z.1.1 z.1.2)
      (E.card*N) := rows fun z hz => s.echo s.fst hz (s.fst.sub z hz)
  have heavy := charge s.cap s.snd s.fst
    (fun _ _ _ _ e => congrArg Prod.swap e) s.fst (frequent c E N) s.freq
  have row : Few (E ×ˢ E) (fun z => ¬Ready c E N h z.1.1 ∧
      (z.2.1 ∈ U z.1.1 ∨ z.2.2 ∈ U z.1.1 ∨ c z.2.1 z.2.2 ∈ F z.1.1 ∨
        z.2.2=z.1.1 ∨ z.2 ∈ legs c E N z.1.1 (U z.1.1) (F z.1.1))) (E.card*(105*N)) := by
    apply rows
    intro z _
    by_cases a : Ready c E N h z.1
    · exact ⟨∅,by simp,fun _ _ p => (p.1 a).elim⟩
    have valid : Few E (fun j => j ∈ legs c E N z.1 (U z.1) (F z.1)) (100*N) :=
      ⟨_,fail _ a,fun _ _ g => g⟩
    exact (((s.list s.fst (us z.1)).add ((s.list s.snd (us z.1)).add
      ((s.paint (fs z.1)).add ((s.joint s.snd z.1).add valid)))).weaken
        (show N+(N+(2*N+(N+100*N))) ≤ 105*N by omega)).imp (fun _ _ e => e.2)
  apply ((((bad.add back).add heavy).swap.add row).weaken (show
      (E.card*N+E.card*N+S.card*(1000*(2*A)*d))+E.card*(105*N) ≤ 110000*(N*N) by
        rw [s.size];linarith only [s.reg,Nat.zero_le (N*N)])).imp
  rintro ⟨x,y⟩ z ⟨ne,miss⟩
  obtain ⟨a,k⟩ := mem_product.mp z
  by_cases t : Ready c E N h x.1
  · exact .inl (.inl (.inl (mem_hubs.mpr ⟨s.roots _ a,t⟩)))
  have e := s.cap.sym y.1 x.1
  by_cases m : c y.1 x.1 = c y.1 y.2
  · exact .inl (.inl (.inr ⟨ne.symm,m⟩))
  by_cases f : c y.1 x.1 ∈ frequent c E N y.2
  · exact .inl (.inr ⟨ne.symm,f⟩)
  refine .inr ⟨t,?_⟩
  by_contra! no
  exact no.2.2.2.2 (leg_mem.mpr ⟨k,no.1,no.2.1,ne,Ne.symm no.2.2.2.1,miss,no.2.2.1,
    e ▸ m,e ▸ f⟩)

theorem plentiful : N < (hubs c T E N h).card*d := by
  by_contra! small
  obtain ⟨F,fs,one⟩ := s.blocked small
  have p := s.cap.pos
  have dp := p.trans s.db
  have mu := mutualCost s.cap s.fst s.fst F fs (show 0 < b*d by positivity)
    (r:=2*(b*d)) (by linarith only [Nat.mul_le_mul_right (d*d*2) s.cap.sq])
  have all := ((one.add one.swap).add mu).bound (by
    rintro ⟨x,y⟩ _
    by_cases e : x.1=y.1
    · exact .inr (.inl e)
    by_cases a : c x.1 y.1 ∈ F x.1
    · by_cases z : c y.1 x.1 ∈ F y.1
      · exact .inr (.inr ⟨a,by rwa [s.cap.sym]⟩)
      exact .inl (.inr ⟨Ne.symm e,z⟩)
    exact .inl (.inl ⟨e,a⟩))
  rw [card_product,s.size] at all
  linarith only [all,Nat.mul_le_mul_left N s.counts.1,
    Nat.mul_le_mul_left N s.counts.2.2.2.2,Nat.mul_pos s.pos s.pos]

end Sample
end Rainbow.Crossing
