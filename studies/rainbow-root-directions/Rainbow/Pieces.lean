import Rainbow.Reservoir

open Finset
namespace Rainbow.Packing
open Long
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {c b : V → V → C} {v w : V} {S T X Y U : Finset V} {F G P Q : Finset C}
  {d h t : ℕ} {bridge : Bool}

/-- A marked middle vertex and two chains of length d. -/
def Twin (c : V → V → C) (S : Finset V) (d : ℕ) (v : V) (T : Finset V) (P : Finset C) :=
  ∃ x y A B I J, Run c S d v x A I ∧ Run c S d v y B J ∧
    (∀ z ∈ A, z ∈ B → z = v) ∧ Disjoint I J ∧ T = A ∪ B ∧ P = I ∪ J

inductive Piece (c : V → V → C) (S : Finset V) (d : ℕ) : Bool → Finset V → Finset C → Prop
  | one {v T P} : Twin c S d v T P → Piece c S d false T P
  | two {v w T Y P Q} : Twin c S d v T P → Twin c S d w Y Q →
      Disjoint T Y → Disjoint P Q → c v w ∉ P → c v w ∉ Q →
      Piece c S d true (T ∪ Y) (insert (c v w) (P ∪ Q))

inductive Pack (c : V → V → C) (S : Finset V) (d : ℕ) (bridge : Bool) :
    ℕ → Finset V → Finset C → Prop
  | empty : Pack c S d bridge 0 ∅ ∅
  | add {t T P Y Q} : Pack c S d bridge t T P → Piece c S d bridge Y Q →
      Disjoint T Y → Disjoint P Q → Pack c S d bridge (t+1) (T ∪ Y) (P ∪ Q)

lemma Twin.root (a : Twin c S d v T P) : v ∈ T := by
  obtain ⟨_,_,_,_,_,_,p,_,_,_,rfl,_⟩ := a
  exact mem_union_left _ p.ends.1

lemma Twin.run (sc : ∀ u v, c u v = c v u) (a : Twin c S d v T P) :
    ∃ x y, Run c S (2*d) x y T P := by
  obtain ⟨x,y,_,_,_,_,p,q,apart,dis,rfl,rfl⟩ := a
  rw [two_mul]
  exact ⟨x,y,(p.reverse sc).join q apart dis⟩

lemma Twin.size (a : Twin c S d v T P) : T.card ≤ 4*d+2 ∧ P.card ≤ 6*d := by
  obtain ⟨_,_,A,B,I,J,p,q,_,_,rfl,rfl⟩ := a
  have := p.count
  have := q.count
  have := card_union_le A B
  have := card_union_le I J
  constructor <;> omega

lemma Piece.size (g : Piece c S d bridge T P) :
    T.card ≤ 12*(d+1) ∧ P.card ≤ 12*(d+1) := by
  cases g with
  | one a => have := a.size;constructor <;> omega
  | @two v w A B I J a b _ _ _ _ =>
    have := a.size
    have := b.size
    have := card_union_le A B
    have := card_union_le I J
    have := card_insert_le (c v w) (I ∪ J)
    constructor <;> omega

lemma Pack.size (g : Pack c S d bridge t T P) :
    T.card ≤ 12*(d+1)*t ∧ P.card ≤ 12*(d+1)*t := by
  induction g with
  | empty => simp
  | @add t T P Y Q _ u _ _ ih =>
    have := u.size
    have := card_union_le T Y
    have := card_union_le P Q
    rw [Nat.mul_succ]
    constructor <;> omega

lemma Twin.keep (a : Twin c S d v T P) (eq : ∀ x y, c x y ∈ P → b x y = c x y) :
    Twin b S d v T P := by
  obtain ⟨x,y,A,B,I,J,p,q,r,e,rfl,rfl⟩ := a
  exact ⟨x,y,A,B,I,J,transfer p Subset.rfl (fun i j m => eq i j (mem_union_left _ m)),
    transfer q Subset.rfl (fun i j m => eq i j (mem_union_right _ m)),r,e,rfl,rfl⟩

lemma Piece.keep (a : Piece c S d bridge T P) (eq : ∀ x y, c x y ∈ P → b x y = c x y) :
    Piece b S d bridge T P := by
  cases a with
  | one a => exact .one (a.keep eq)
  | @two v w A B I J a g e f l r =>
    have h := eq v w (mem_insert_self ..)
    have p := a.keep (b:=b) (fun x y m => eq x y (mem_insert_of_mem (mem_union_left _ m)))
    have q := g.keep (b:=b) (fun x y m => eq x y (mem_insert_of_mem (mem_union_right _ m)))
    simpa only [h] using Piece.two p q e f (by rwa [h]) (by rwa [h])

/-- Any palette meeting every piece pays one distinct label per packed piece. -/
theorem hit (cover : ∀ Y Q, Piece c S d bridge Y Q → ¬ Disjoint Q F)
    (g : Pack c S d bridge t T P) : t ≤ (P ∩ F).card := by
  induction g with
  | empty => exact Nat.zero_le _
  | @add m A I B J _ p _ dis ih =>
    obtain ⟨i,a,b⟩ := not_disjoint_iff.mp (cover B J p)
    have sub : insert i (I ∩ F) ⊆ (I ∪ J) ∩ F := by
      refine insert_subset (mem_inter.mpr ⟨mem_union_right _ a,b⟩) ?_
      exact inter_subset_inter (subset_union_left ..) Subset.rfl
    have ne : i ∉ I ∩ F := fun z => disjoint_left.mp dis (mem_inter.mp z).1 a
    apply le_trans _ (card_le_card sub)
    rw [card_insert_of_not_mem ne]
    omega

lemma twinAt (g : Fresh c S F v d h) (u : U.card + (2*d+1) ≤ h)
    (f : G.card+3*d ≤ h) (o : v ∉ U) :
    ∃ T P, Twin c S d v T P ∧ Disjoint T U ∧ Disjoint P (F ∪ G) := by
  obtain ⟨x,A,I,p,s,l⟩ := g U G (by omega) (by omega) o
  have a := p.count
  obtain ⟨y,B,J,q,e,r⟩ := g (U ∪ A.erase v) (G ∪ I)
    ((card_union_le ..).trans ((Nat.add_le_add_left (card_erase_le ..) _).trans (by omega)))
    ((card_union_le ..).trans (by omega)) (by simp [o])
  rw [← union_assoc] at r
  exact ⟨_,_,⟨x,y,A,B,I,J,p,q,fun z m n => by
    by_contra ne
    exact disjoint_left.mp e n (mem_union_right _ (mem_erase.mpr ⟨ne,m⟩)),
    (disjoint_union_right.mp r).2.symm,rfl,rfl⟩,
    disjoint_union_left.mpr ⟨s,(disjoint_union_right.mp e).1⟩,
    disjoint_union_left.mpr ⟨l,(disjoint_union_right.mp r).1⟩⟩

theorem glue (a : Fresh c S F v d h) (b : Fresh c S F w d h)
    (room : 9*d+4 ≤ h) (ne : v ≠ w) (free : c v w ∉ F) :
    ∃ T P, Piece c S d true T P ∧ Disjoint P F := by
  let i := c v w
  obtain ⟨A,I,p,s,l⟩ := twinAt a (U:={w}) (G:={i}) (by simp;omega) (by simp;omega) (by simpa using ne)
  have z := p.size
  have wa : w ∉ A := fun m => disjoint_left.mp s m (mem_singleton_self _)
  obtain ⟨B,J,q,e,r⟩ := twinAt b (U:=A) (G:=insert i I)
    (by omega) ((Nat.add_le_add_right (card_insert_le ..) _).trans (by omega)) wa
  have li := disjoint_union_right.mp l
  have rj := disjoint_union_right.mp r
  refine ⟨_,_,.two p q e.symm (rj.2.mono_right (subset_insert ..)).symm
    (fun m => disjoint_left.mp li.2 m (mem_singleton_self _))
    (fun m => disjoint_left.mp rj.2 m (mem_insert_self ..)),?_⟩
  exact disjoint_insert_left.mpr ⟨free,disjoint_union_left.mpr ⟨li.1,rj.1⟩⟩

end Rainbow.Packing
