import Rainbow.Universal110
open Finset
namespace Rainbow.Directions
open Packing

structure Pattern where
  main : Shape
  peer : Shape
  tail : Shape
  double : Bool

noncomputable def Pattern.r (p : Pattern) := depth p.main
noncomputable def Pattern.h (p : Pattern) := cost p.main + cost p.peer + cost p.tail + 3
def Valid (p : Pattern) := 2 ≤ p.r ∧ Legal p.main ∧
  (p.double = true → Legal p.peer ∧ depth p.peer = p.r ∧ Legal p.tail ∧ depth p.tail < p.r)

variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S A B U X Y : Finset V} {F G I J : Finset C} {c : V → V → C}
  {v w : V} {h d i : ℕ} {p : Pattern}

/-- In the double case both of the two straight edges leave the main root. -/
inductive Copy (c : V → V → C) (S : Finset V) (p : Pattern) : Finset V → Finset C → Prop
  | one {v A I} : p.double = false → Tree c S p.main v A I → Copy c S p A I
  | bend {v w y A B D I J K} : p.double = true →
      Tree c S p.main v A I → Tree c S p.peer w B J → Tree c S p.tail y D K →
      Disjoint B A → Disjoint D (A ∪ B) → Disjoint J I → Disjoint K (I ∪ J) →
      c v w ≠ c v y → c v w ∉ (I ∪ J) ∪ K → c v y ∉ (I ∪ J) ∪ K →
      Copy c S p ((A ∪ B) ∪ D) (insert (c v w) (insert (c v y) ((I ∪ J) ∪ K)))

lemma Copy.lift (g : Copy c S p A I) (s : S ⊆ Y) : A ⊆ S ∧ Copy c Y p A I := by
  cases g with
  | one e a => exact ⟨a.trunk.2.1,.one e (a.lift s)⟩
  | bend e a b d f j i k l m n =>
    exact ⟨union_subset (union_subset a.trunk.2.1 b.trunk.2.1) d.trunk.2.1,
      .bend e (a.lift s) (b.lift s) (d.lift s) f j i k l m n⟩

lemma Copy.size (g : Copy c S p A I) : A.card ≤ p.h ∧ I.card ≤ p.h := by
  unfold Pattern.h
  cases g with
  | one _ a => have := a.size;constructor <;> omega
  | @bend v w y A B D I J K _ a b d _ _ _ _ _ _ _ =>
    have := a.size
    have := b.size
    have := d.size
    have := card_union_le A B
    have := card_union_le (A ∪ B) D
    have := card_union_le I J
    have := card_union_le (I ∪ J) K
    have := card_insert_le (c v y) ((I ∪ J) ∪ K)
    have := card_insert_le (c v w) (insert (c v y) ((I ∪ J) ∪ K))
    constructor <;> omega

lemma Copy.core (g : Copy c S p A I) (valid : Valid p) {b : Bool}
    (allow : b = true → p.double = true) : ∃ T P, Piece c S p.r b T P ∧ P ⊆ I := by
  cases g with
  | one e a =>
    obtain ⟨T,_,P,j,t⟩ := a.trunk.2.2
    cases b with
    | false => exact ⟨_,_,.one t,j⟩
    | true => exact (Bool.false_ne_true (e.symm.trans (allow rfl))).elim
  | @bend v w y A B D I J K e a b' _ dis _ splitP _ _ ne _ =>
    obtain ⟨T,m,P,j,t⟩ := a.trunk.2.2
    obtain ⟨Z,n,Q,l,z⟩ := b'.trunk.2.2
    rw [(valid.2.2 e).2.1] at z
    cases b with
    | false =>
      exact ⟨_,_,.one t,fun _ h => mem_insert_of_mem (mem_insert_of_mem
        (mem_union_left _ (mem_union_left _ (j h))))⟩
    | true =>
      have free : c v w ∉ P ∪ Q := fun i => ne (mem_union_left _ (union_subset_union j l i))
      simp only [mem_union,not_or] at free
      exact ⟨_,_,.two t z ((dis.symm.mono_left m).mono_right n)
        ((splitP.symm.mono_left j).mono_right l) free.1 free.2,
        insert_subset_insert _ ((union_subset_union j l).trans
          (subset_union_left.trans (subset_insert ..)))⟩

set_option maxHeartbeats 1100000 in
theorem assemble (valid : Valid p) (many : (pool c S F p.h p.r).Nonempty)
    (connect : p.double = true → Turn c (pool c S F p.h p.r) (pool c S F p.h (p.r-1)) F) :
    ∃ T P, Copy c S p T P ∧ Disjoint P F := by
  cases b : p.double with
  | false =>
    obtain ⟨v,hv⟩ := many
    obtain ⟨A,I,t,_,g⟩ := grow valid.2.1 (member.mp hv).2 (U:=∅) (G:=∅)
      (by simp;unfold Pattern.h;omega) (by simp;unfold Pattern.h;omega) (by simp)
    exact ⟨_,_,.one b t,by simpa using g⟩
  | true =>
    obtain ⟨peer,eq,tail,lt⟩ := valid.2.2 b
    obtain ⟨v,hv,w,hw,y,hy,vw,vy,wy,fw,fy,diff⟩ := connect b
    let L : Finset C := {c v w,c v y}
    have l : L.card ≤ 2 := (card_insert_le ..).trans (by simp)
    have s : ({w,y} : Finset V).card ≤ 2 := (card_insert_le ..).trans (by simp)
    obtain ⟨A,I,t,u,f⟩ := grow valid.2.1 (member.mp hv).2 (U:={w,y}) (G:=L)
      (by unfold Pattern.h;omega) (by unfold Pattern.h;omega) (by simp [vw,vy])
    have := t.size
    have right := (member.mp hw).2
    rw [← eq] at right
    simp only [disjoint_insert_right,disjoint_singleton_right] at u
    obtain ⟨B,J,r,j,k⟩ := grow peer right (U:=insert y A) (G:=L ∪ I)
      (by have := card_insert_le y A;unfold Pattern.h;omega)
      (by have := card_union_le L I;unfold Pattern.h;omega) (by simp [wy,u.1])
    have := r.size
    rw [disjoint_insert_right] at j
    obtain ⟨D,K,z,o,m⟩ := grow tail (truncateTower (by omega) (member.mp hy).2)
      (U:=A ∪ B) (G:=L ∪ (I ∪ J))
      (by have := card_union_le A B;unfold Pattern.h;omega)
      (by have := card_union_le I J;have := card_union_le L (I ∪ J);unfold Pattern.h;omega)
      (by simp [u.2,j.1])
    simp only [disjoint_union_right] at f k m
    have outside : Disjoint ((I ∪ J) ∪ K) L := disjoint_union_left.mpr
      ⟨disjoint_union_left.mpr ⟨f.2,k.2.1⟩,m.2.1⟩
    refine ⟨_,_,.bend b t r z j.2 o k.2.2 (disjoint_union_right.mpr m.2.2) diff
      (fun i => disjoint_left.mp outside i (mem_insert_self ..))
      (fun i => disjoint_left.mp outside i (mem_insert_of_mem (mem_singleton_self _))),?_⟩
    exact disjoint_insert_left.mpr ⟨fw,disjoint_insert_left.mpr ⟨fy,disjoint_union_left.mpr
      ⟨disjoint_union_left.mpr ⟨f.1,k.1⟩,m.1⟩⟩⟩

end Rainbow.Directions
