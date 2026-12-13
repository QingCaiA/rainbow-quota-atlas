import Rainbow.Scales
import Rainbow.LongCore1

open Finset
namespace Rainbow.Long
open Nested
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T X Y Z : Finset V} {B D F : Finset C} {c : V → V → C}
  {v w y z x : V} {b A d q a t r i j m n L : ℕ}

variable {R : ℕ} {ρ : V → ℕ} {f : V → Finset C}

lemma centralFan (hr : 2 ≤ r) (pl : 1 ≤ L) (pr : 1 ≤ R)
    (K : Caps c S D (amount L R r 1) ((peak L R r)))
    (tiny : ∀ i ∈ D, mass c S {i} ≤ 2*amount L R r 0)
    (sn : S.card ≤ (scale L R (4*r+4)))
    (gate : Gate c S ρ f) (rk : ∀ v ∈ S, ρ v < allowance r) (fs : ∀ v, (f v).card ≤ allowance r)
    (mu : 2*(coefficient r*(scale L R (4*r+2))*amount L R r 0) ≤ mass c S D)
    (ts : T ⊆ S) (few : 4*T.card*allowance r ≤ (coefficient r+1)*(scale L R (4*r+2))) :
    ∃ z Y, Fans (allowance r) c S D z Y (amount L R r 1) ∧ ∀ y ∈ Y, y ∉ T := by
  have pp := fun (u v : ℕ) (e : u ≤ v) => scaleMono (L:=L) pr e
  apply anchor (L:=cutoff (allowance r)) K gate rk fs tiny (b:=(scale L R (4*r))) (t:=amount L R r 0)
    (by unfold amount;apply pp;omega) (amountPos pl pr _ _)
  · apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ sn)).trans
    apply threeFour pl pr;omega
  · apply pairThree pl pr;omega
  · refine ⟨(scale L R (3*r+2)),?_,?_,?_⟩
    · unfold amount;apply pp;omega
    · rw [pow_two];apply pairMono pr;omega
    apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left sn 2)).trans
    apply cubeFour pl pr;omega
  · exact le_rfl
  · exact cutpos _
  · exact ts
  have eq : (scale L R (4*r))*amount L R r 1 = (scale L R (4*r+2))*amount L R r 0 := by
    apply pairEqual;omega
  rw [eq]
  apply lt_of_lt_of_le _ mu
  have le : cost (allowance r) (cutoff (allowance r)) + 1 < coefficient r := by
    unfold coefficient;omega
  linarith only [Nat.mul_le_mul_right (amount L R r 0) few,Nat.mul_lt_mul_of_pos_right le
    (Nat.mul_pos (by unfold scale;positivity : 0 < (scale L R (4*r+2))) (amountPos pl pr r 0))]

/- No disjointness of populations, or structural restriction on the realization. -/
set_option maxHeartbeats 1100000 in
theorem hierarchy (hr : 2 ≤ r) (pl : 1 ≤ L) (pr : 1 ≤ R) (sn : S.card ≤ (scale L R (4*r+4)))
    (sc : ∀ u v, c u v = c v u)
    (all : ∀ l, mass c S {l} ≤ 2*(peak L R r))
    (B : ℕ → Finset C)
    (small : ∀ j ≤ r, ∀ l ∈ B j, mass c S {l} ≤ 2*amount L R r j)
    (upper : ∀ j ≤ r, mass c S (B j) ≤ 2*((coefficient r+1)*(scale L R (4*r+2))*amount L R r j))
    {e : ℕ} (he : e ≤ 1)
    (mu : ∀ j ≤ r, e ≤ j → 2*(coefficient r*(scale L R (4*r+2))*amount L R r j) ≤ mass c S (B j)) :
    ∀ m ≤ 2*r+1-e, Inside c S m := by
  intro m hm
  by_contra no
  have bad : Short r c S := by
    intro n v w T P t
    by_contra! large
    exact no (copy sc t (by omega))
  obtain ⟨p⟩ := profile hr sc bad
  obtain ⟨f,fs,gate⟩ := p.gate
  have rk (v) (_ : v ∈ S) : p.ht v < allowance r := by
    have := p.bound v;unfold allowance;omega
  have cap (j) (h : 1 ≤ j) (l : j ≤ r) : Caps c S (B j) (amount L R r j) ((peak L R r)) :=
    ⟨sc,amountPos pl pr r j,by rw [pow_two];apply oneTwo pl pr;omega,
      all,small j l⟩
  have topCap (j) (h : j ≤ r) : amount L R r j ≤ (scale L R (4*r+2)) :=
    (amountLe (L:=L) pr r h).trans_eq (amountLast L R r)
  by_cases odd : e = 0
  case neg =>
    have strict : ∀ n v w T P, Run c S n v w T P → n < 2*r := by
      intro n v w T P t
      by_contra! large
      exact no (copy sc t (by omega))
    refine evenPop hr p sc strict (a:=amount L R r 0) (d:=amount L R r 1) ?_ (amountPos pl pr _ _)
      (topCap 1 (by omega)) (fun j => B (j+1)) (fun j => amount L R r (j+1)) (amount L R r)
      (fun j hj => raiseCap (cap _ (by omega) hj) (topCap _ hj))
      (fun j hj => small _ hj) (fun _ _ => amountLe (L:=L) pr _ (Nat.zero_le _))
      (fun _ _ => amountLe (L:=L) pr _ (Nat.zero_le _)) ?_ ?_ ?_
    · apply oneTwo pl pr;omega
    · intro j _
      apply oneTwo pl pr;omega
    · exact fun _ _ ij _ => amountLe (L:=L) pr _ ij
    exact fun j hj => bigRows pl pr hj (cap _ (by omega) hj) sn gate rk fs (mu _ hj (by omega))
  let T := (range r).biUnion fun j => high c S (B (j+1)) (cutoff (allowance r)*(scale L R (4*r+2)))
  have ts : T ⊆ S := by
    intro y hy
    obtain ⟨_,_,m⟩ := mem_biUnion.mp hy
    exact (mem_filter.mp m).1
  have few : 4*T.card*allowance r ≤ (coefficient r+1)*(scale L R (4*r+2)) := by
    apply unionSmall (fun j => B (j+1)) (by unfold scale;positivity)
    intro j hj
    apply (upper _ hj).trans
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (topCap _ hj))
  have K0 : Caps c S (B 0) (amount L R r 1) ((peak L R r)) :=
    ⟨sc,amountPos pl pr _ _,(cap 1 le_rfl (by omega)).sq,all,
      fun l hl => (small 0 (Nat.zero_le r) l hl).trans (Nat.mul_le_mul_left _ (amountLe (L:=L) pr _ (by decide)))⟩
  obtain ⟨z,Y,g,out⟩ := centralFan hr pl pr K0 (small _ (Nat.zero_le _)) sn gate rk fs
    (mu _ (Nat.zero_le _) (by omega)) ts few
  refine populations hr p bad K0 g (small _ (Nat.zero_le _)) ?_ (amountPos pl pr _ _)
    (topCap 1 (by omega)) (fun j => B (j+1)) (fun j => amount L R r (j+1)) (amount L R r)
    (fun j hj => raiseCap (cap _ (by omega) hj) (topCap _ hj))
    (fun j hj => small _ hj) (fun _ _ => amountLe (L:=L) pr _ (Nat.zero_le _))
    (fun _ _ => amountLe (L:=L) pr _ (Nat.zero_le _)) ?_ ?_ ?_ ?_
  · apply oneTwo pl pr;omega
  · intro j _
    apply oneTwo pl pr;omega
  · exact fun _ _ ij _ => amountLe (L:=L) pr _ ij
  · intro y hy j hj
    exact le_of_not_gt (fun h => out y hy (mem_biUnion.mpr ⟨j,mem_range.mpr hj,
      mem_filter.mpr ⟨(mem_nbr.mp (g.2.1 hy)).1,h⟩⟩))
  exact fun j hj => bigRows pl pr hj (cap _ (by omega) hj) sn gate rk fs (mu _ hj (by omega))

end Rainbow.Long
