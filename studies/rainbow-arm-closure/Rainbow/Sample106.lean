import Rainbow.ObserverPair

/-! A large sparse bipartite sample of small-colour incidences.
No rank or triangle hypotheses are needed for the five-edge path lemma. -/
open Finset
namespace Rainbow.Crossing
open Nested
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {c : V → V → C} {S T U : Finset V} {B F : Finset C}
  {E : Finset (V × V)} {d b A h N : ℕ} {v w : V}

structure Sample (c : V → V → C) (S T : Finset V) (B : Finset C)
    (E : Finset (V × V)) (b A d N h : ℕ) : Prop where
  cap : Caps c S B b A
  pts : E ⊆ pairs c S B
  roots : ∀ e ∈ E, e.1 ∈ T
  fst : MapCap E Prod.fst S d
  snd : MapCap E Prod.snd S d
  size : E.card = 1000*N
  pos : 1 ≤ N
  db : b ≤ d
  budget : (h+1)*(b*d) ≤ N
  reg : S.card*(1000*(2*A)*d) ≤ N*N

noncomputable def frequent (c : V → V → C) (E : Finset (V × V)) (N : ℕ) (v : V) :=
  (E.image (fun e => c v e.2)).filter fun i => N < (E.filter fun e => c v e.2 = i).card

def Leg (c : V → V → C) (E : Finset (V × V)) (N : ℕ)
    (v : V) (U : Finset V) (F : Finset C) (e : V × V) :=
  e.1 ∉ U ∧ e.2 ∉ U ∧ v ≠ e.1 ∧ v ≠ e.2 ∧ c v e.1 ∉ F ∧
    c e.1 e.2 ∉ F ∧ c v e.1 ≠ c e.1 e.2 ∧ c v e.1 ∉ frequent c E N e.2

noncomputable def legs (c : V → V → C) (E : Finset (V × V)) (N : ℕ)
    (v : V) (U : Finset V) (F : Finset C) := by
  classical
  exact E.filter (Leg c E N v U F)

def Ready (c : V → V → C) (E : Finset (V × V)) (N h : ℕ) (v : V) :=
  ∀ U : Finset V, ∀ F : Finset C, U.card ≤ h → F.card ≤ h →
    100*N < (legs c E N v U F).card

omit [DecidableEq V] in
lemma leg_mem {e : V × V} : e ∈ legs c E N v U F ↔ e ∈ E ∧ Leg c E N v U F e := by
  classical
  exact mem_filter

omit [DecidableEq V] in
lemma sample_rare {i : C} (out : i ∉ frequent c E N v) :
    (E.filter fun e => c v e.2 = i).card ≤ N := by
  by_contra! bad
  obtain ⟨e,he⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) bad)
  exact out (mem_filter.mpr ⟨mem_image.mpr ⟨e,mem_filter.mp he⟩,bad⟩)

namespace Sample
variable (s : Sample c S T B E b A d N h)
include s

lemma counts : d ≤ N ∧ h*d ≤ N ∧ h*(2*b) ≤ 2*N ∧ b*d ≤ N ∧ h*(b*d) ≤ N := by
  have low := Nat.le_mul_of_pos_left d s.cap.pos
  have p : 0 < d := s.cap.pos.trans s.db
  have a := s.budget
  rw [Nat.succ_mul] at a
  have t := Nat.mul_le_mul_left h low
  have k := Nat.mul_le_mul_left h (Nat.le_mul_of_pos_right b p)
  refine ⟨by omega,by omega,?_,by omega,by omega⟩
  rw [← mul_assoc,mul_comm h 2,mul_assoc];omega

lemma freq (x : V) : (frequent c E N x).card ≤ 1000 := by
  let Z := frequent c E N x
  have z : Z.card*N ≤ E.card := by
    calc
      _ = ∑ _i ∈ Z, N := by simp
      _ ≤ ∑ i ∈ Z, (E.filter fun e => c x e.2 = i).card :=
        sum_le_sum fun _ hi => (mem_filter.mp hi).2.le
      _ ≤ _ := by rw [sum_card_fiberwise_eq_card_filter];exact card_filter_le ..
  rw [s.size] at z
  exact Nat.le_of_mul_le_mul_right z s.pos

lemma list {u : V × V → V} (m : MapCap E u S d) (hu : U.card ≤ h) :
    Few E (fun e => u e ∈ U) N := by
  refine ⟨U.biUnion fun x => E.filter fun e => u e=x,
    (card_biUnion_le_card_mul _ _ d (fun x _ => m.cap x)).trans
      ((Nat.mul_le_mul_right d hu).trans s.counts.2.1),?_⟩
  exact fun _ he e => mem_biUnion.mpr ⟨_,e,mem_filter.mpr ⟨he,rfl⟩⟩

lemma paint (hf : F.card ≤ h) :
    Few E (fun e => c e.1 e.2 ∈ F) (2*N) := by
  refine ⟨pairs c S (F ∩ B),(mass_bound _ _ _ _ (fun _ g => s.cap.small _ (mem_inter.mp g).2)).trans
    ((Nat.mul_le_mul_right _ ((card_le_card inter_subset_left).trans hf)).trans s.counts.2.2.1),?_⟩
  rintro ⟨x,y⟩ he p
  obtain ⟨a,l,n,g⟩ := mem_pairs.mp (s.pts he)
  exact mem_pairs.mpr ⟨a,l,n,mem_inter.mpr ⟨p,g⟩⟩

lemma echo {u : V × V → V} (m : MapCap E u S d) {e : V × V} (he : e ∈ E)
    (hv : v ∈ S) :
    Few E (fun z => v ≠ u z ∧ c v (u z) = c e.1 e.2) N := by
  let Y := nbr c S {c e.1 e.2} v
  have bd : Y.card ≤ b := degree_bound s.cap.sym hv
    (s.cap.small _ (mem_pairs.mp (s.pts he)).2.2.2)
  refine ⟨Y.biUnion fun x => E.filter fun i => u i=x,
    (card_biUnion_le_card_mul _ _ d (fun x _ => m.cap x)).trans
      ((Nat.mul_le_mul_right _ bd).trans s.counts.2.2.2.1),?_⟩
  exact fun _ hz p => mem_biUnion.mpr ⟨_,mem_nbr.mpr ⟨m.sub _ hz,p.1,mem_singleton.mpr p.2⟩,
    mem_filter.mpr ⟨hz,rfl⟩⟩

lemma cross (hf : F.card ≤ h) :
    Few (E ×ˢ E) (fun z => z.1.2 ≠ z.2.2 ∧ c z.1.2 z.2.2 ∈ F) (2*N*N) := by
  have a := liftPairs s.snd s.snd (pairs c S F)
  have p := (mass_bound c S F A (fun i _ => s.cap.all i)).trans (Nat.mul_le_mul_right _ hf)
  have b1 := Nat.mul_le_mul_right (d*d) (Nat.mul_le_mul_left h (Nat.mul_le_mul_left 2 s.cap.sq))
  have t := Nat.mul_le_mul s.counts.2.2.2.2 s.counts.2.2.2.1
  apply (a.weaken (show (pairs c S F).card*(d*d) ≤ 2*N*N by
    change mass c S F * _ ≤ _
    linarith only [Nat.mul_le_mul_right (d*d) p,b1,t])).imp
  intro z hz g
  exact mem_pairs.mpr ⟨s.snd.sub _ (mem_product.mp hz).1,s.snd.sub _ (mem_product.mp hz).2,g⟩

lemma joint {u : V × V → V} (m : MapCap E u S d) (v : V) :
    Few E (fun z => u z=v) N :=
  ⟨_,(m.cap v).trans s.counts.1,fun _ a e => mem_filter.mpr ⟨a,e⟩⟩

end Sample
end Rainbow.Crossing
