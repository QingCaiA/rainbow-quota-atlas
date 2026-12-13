import Rainbow.Scan92

/-!
The comparison is charged at the first endpoint only when the other edge presents its
first coordinate. Both sample coordinates will be used when orienting the comparison.
-/

open Finset
namespace Rainbow.Ranks
open Nested
open Long (Gate)
variable {I V C : Type*} [DecidableEq V] [DecidableEq C]
  {E : Finset I} {x y : I → V} {S T R : Finset V} {B D : Finset C}
  {c : V → V → C} {F : V → Finset C} {r : V → ℕ} {b A d q L t σ : ℕ}
def Test (flag : Prop) (c : V → V → C) (F : V → Finset C) (x y w : V) :=
  (¬Hit c F w x ∧ ¬Hit c F w y) ∨
  (x=w ∨ (c x w ∈ F x ∧ c x w ∈ F w)) ∨
  (y=w ∨ (c y w ∈ F y ∧ c y w ∈ F w)) ∨
  (flag ∧ y≠w ∧ c y w ∈ F x) ∨
  (x≠w ∧ c x w = c x y) ∨ (y≠w ∧ c y w = c x y)

set_option maxHeartbeats 850000 in
lemma compareAt {flag : Prop} (H : Caps c S B b A) (a : MapCap E x S d) (g : MapCap E y S d)
    (edge : ∀ i ∈ E, c (x i) (y i) ∈ B)
    (size : ∀ v, (F v).card ≤ (σ+1))
    (obs : ∀ w ∈ S, Few E (fun i => ¬Hit c F w (x i) ∧ ¬Hit c F w (y i)) (11000000*(σ+1)*(d*b)))
    (bd : b ≤ d) (ca : Cheap σ c E x y (d*b))
    (w : I → V) (h : MapCap E w S d) (he : flag → w=x) :
    Few (E ×ˢ E) (fun z => Test flag c F (x z.1) (y z.1) (w z.2))
      (12000000*(σ+1)*E.card*(d*b)+10000000000000*(σ+1)^2*(d*b)^2) := by
  classical
  have bp := H.pos
  have dp := bp.trans bd
  have mu {v} (e : MapCap E v S d) :=
    mutualCost H e h F size (show 0 < d*b by positivity)
      (r:=2*(d*b)) (by linarith only [Nat.mul_le_mul_left (2*d*d) H.sq])
  have first : Few (E ×ˢ E) (fun z => ¬Hit c F (w z.1) (x z.2) ∧ ¬Hit c F (w z.1) (y z.2))
      (E.card*(11000000*(σ+1)*(d*b))) := rows fun i hi => obs _ (h.sub i hi)
  have rep (v : I → V) (l : MapCap E v S d) :
      Few (E ×ˢ E) (fun z => v z.1 ≠ w z.2 ∧ c (v z.1) (w z.2) = c (x z.1) (y z.1)) (E.card*(b*d)) := by
    apply rows
    intro i hi
    let N := nbr c S {c (x i) (y i)} (v i)
    have small : N.card ≤ b := degree_bound H.sym (l.sub _ hi) (H.small _ (edge i hi))
    refine ⟨N.biUnion fun u => E.filter fun j => w j = u,
      (card_biUnion_le_card_mul _ _ d (fun u _ => h.cap u)).trans (Nat.mul_le_mul_right _ small),?_⟩
    rintro j hj ⟨n,e⟩
    exact mem_biUnion.mpr ⟨_,mem_nbr.mpr ⟨h.sub _ hj,n,mem_singleton.mpr e⟩,mem_filter.mpr ⟨hj,rfl⟩⟩
  have ch : Few (E ×ˢ E) (fun z => flag ∧ y z.1 ≠ w z.2 ∧ c (y z.1) (w z.2) ∈ F (x z.1))
      (10000000000000*(σ+1)^2*(d*b)^2) := by
    apply (ca F size).imp
    rintro i _ ⟨fl,a⟩
    rwa [he fl] at a
  exact (first.swap.add ((mu a).add ((mu g).add (ch.add
    ((rep x a).add (rep y g)))))).weaken (by
      linarith only [Nat.mul_le_mul_left (E.card*d) bp,Nat.zero_le (E.card*d*b),Nat.zero_le (σ*E.card*d*b)])

omit [DecidableEq V] [DecidableEq C] in
lemma excluded {a p w z : V} (sc : ∀ u v, c u v = c v u) (h : Gate c S r F)
    (as' : a ∈ S) (ps : p ∈ S) (ws : w ∈ S) (ap : a ≠ p)
    (same : r a ≤ r w) (free : c a p ∉ F a)
    (l : ¬Test True c F a p w) (r1 : ¬Test False c F a p z)
    (k : ¬Test True c F w z a) (m : ¬Test False c F w z p) :
    c a w ∈ F a := by
  unfold Test Hit at l r1 k m
  simp only [not_or] at l r1 k m
  by_contra un
  have aw := l.2.1.1
  have pw := l.2.2.1.1
  have i : c w p ∉ F a := by rw [sc w p];exact fun e => l.2.2.2.1 ⟨trivial,pw,e⟩
  have eq : c a w = c w p := by
    by_contra n
    exact l.2.2.2.2.1 ⟨aw,h.eq as' ws ps same un free i aw ap
      (Ne.symm pw) n (by rw [sc w p];exact fun e => l.2.2.2.2.2 ⟨pw,e.symm⟩)⟩
  have atw : c a w ∈ F w := by
    by_contra bad
    exact l.1 ⟨⟨Ne.symm aw,by rwa [sc w a]⟩,⟨Ne.symm pw,by rwa [← eq]⟩⟩
  have atp : c p w ∉ F p := by
    rw [sc p w,← eq]
    intro bad
    exact l.2.2.1.2 (by rw [sc p w,← eq];exact ⟨bad,atw⟩)
  have az : c a z ∈ F a := of_not_not (fun n => k.1 ⟨⟨aw,un⟩,⟨r1.2.1.1,n⟩⟩)
  have pz : c p z ∈ F p := of_not_not (fun n => m.1 ⟨⟨pw,atp⟩,⟨r1.2.2.1.1,n⟩⟩)
  exact r1.1 ⟨⟨Ne.symm r1.2.1.1,by rw [sc z a];exact fun e => r1.2.1.2 ⟨az,e⟩⟩,
    ⟨Ne.symm r1.2.2.1.1,by rw [sc z p];exact fun e => r1.2.2.1.2 ⟨pz,e⟩⟩⟩

end Rainbow.Ranks
