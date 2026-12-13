import Rainbow.Collision
import Rainbow.Roots
open Finset
namespace Rainbow.ChainRate
variable {V C : Type*} [DecidableEq V] [DecidableEq C] {c : V → V → C}
  {S Y Z T : Finset V} {B D : Finset C} {v w : V} {h b A a : ℕ}

lemma almost_same (H : Caps c S B b A) (K : Caps c S D b A) (hh : 3 ≤ h)
    (bad : ¬ Fork c S h) (hv : v ∈ S) (rv : RootSupply c S v h)
    (hw : w ∈ S) (rw : RootSupply c S w h)
    (wide : 16*b < (nbr c S B w).card) :
    (nbr c S D v).card ≤ (nbr c S D v ∩ {y ∈ S | w ≠ y ∧ c w y = c v y}).card + 40*b := by
  classical
  let N := nbr c S D v
  let M := N ∩ {y ∈ S | w ≠ y ∧ c w y = c v y}
  by_cases vw : v = w
  · have sub : N ⊆ M := by
      intro y hy
      obtain ⟨ys,vy,_⟩ := mem_nbr.mp hy
      exact mem_inter.mpr ⟨hy,mem_filter.mpr ⟨ys,by rw [← vw];exact ⟨vy,rfl⟩⟩⟩
    exact (card_le_card sub).trans (Nat.le_add_right _ _)
  let i := c v w
  let U := N.filter fun y => ¬ FinishAt c N v 4 y
  let X := N.filter fun y => c v y = i
  let Y := N.filter fun y => FinishAt c N v 4 y ∧ w ≠ y ∧ c w y = i ∧ c v y ≠ i
  have few : U.card ≤ 1+2*(4+4*b+b)+2*4*b :=
    bridge_bad K hv (filter_subset _ _) (fun _ hy => (mem_filter.mp hy).2)
  have nx : X.card ≤ b := by
    by_cases j : i ∈ D
    · apply le_trans _ (degree_bound K.sym hv (K.small _ j))
      apply card_le_card
      intro y hy
      obtain ⟨p,q⟩ := mem_filter.mp hy
      obtain ⟨u,t,_⟩ := mem_nbr.mp p
      exact mem_nbr.mpr ⟨u,t,mem_singleton.mpr q⟩
    have : X = ∅ := by
      apply subset_empty.mp
      intro y hy
      obtain ⟨p,q⟩ := mem_filter.mp hy
      exact (j (q ▸ (mem_nbr.mp p).2.2)).elim
    simp [this]
  have ny : Y.card ≤ 8*b := disagree H K bad hv hw rw vw wide i
    (filter_subset _ _) (fun _ hy => (mem_filter.mp hy).2.1) (fun _ hy => (mem_filter.mp hy).2.2)
  have sub : N ⊆ M ∪ U ∪ X ∪ Y := by
    intro y hy
    obtain ⟨ys,vy,_⟩ := mem_nbr.mp hy
    by_cases f : FinishAt c N v 4 y
    case neg => exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hy,f⟩)))
    by_cases d : c v y = i
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hy,d⟩))
    have wy : w ≠ y := fun e => d (congrArg (c v) e.symm)
    by_cases e : c w y = i
    · exact mem_union_right _ (mem_filter.mpr ⟨hy,f,wy,e,d⟩)
    have eq := rigid hh bad hv rv rw hw ys vw vy wy (Ne.symm d) (Ne.symm e)
    exact mem_union_left _ (mem_union_left _ (mem_union_left _
      (mem_inter.mpr ⟨hy,mem_filter.mpr ⟨ys,wy,eq.symm⟩⟩)))
  have cost : N.card ≤ M.card + U.card + X.card + Y.card :=
    (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right ((card_union_le _ _).trans
        (Nat.add_le_add_right (card_union_le _ _) _)) _))
  change N.card ≤ M.card + 40*b
  have := H.pos
  omega

/-- A large row in the second palette cannot be imitated by too many
large rows in the first. Matching a column consumes its actual colour cap. -/
lemma exchange (H : Caps c S B b A) (K : Caps c S D b A) (hh : 3 ≤ h)
    (bad : ¬ Fork c S h) (tiny : ∀ i ∈ D, mass c S {i} ≤ 2*a)
    (sub : T ⊆ abundant c S h) (wide : ∀ w ∈ T, 16*b < (nbr c S B w).card)
    (many : 2*a < T.card) (hv : v ∈ abundant c S h) :
    (nbr c S D v).card ≤ 80*b := by
  let N := nbr c S D v
  let M := fun w => N ∩ {y ∈ S | w ≠ y ∧ c w y = c v y}
  have rows (w) (hw : w ∈ T) : N.card ≤ (M w).card + 40*b :=
    almost_same H K hh bad (mem_abundant.mp hv).1 (mem_abundant.mp hv).2
      (mem_abundant.mp (sub hw)).1 (mem_abundant.mp (sub hw)).2 (wide w hw)
  have eq : (∑ w ∈ T, (M w).card) =
      ∑ y ∈ N, (T.filter fun w => y ∈ S ∧ w ≠ y ∧ c w y = c v y).card := by
    simp only [M,card_eq_sum_ones,sum_filter,← filter_mem_eq_inter,mem_filter]
    rw [sum_comm]
  have total : (∑ w ∈ T, (M w).card) ≤ N.card*a := by
    rw [eq,← sum_const_nat (s := N) (f := fun _ => a) (fun _ _ => rfl)]
    apply sum_le_sum
    intro y hy
    obtain ⟨ys,_,col⟩ := mem_nbr.mp hy
    apply le_trans _ (degree_bound K.sym ys (tiny _ col))
    apply card_le_card
    intro w hw
    obtain ⟨wt,_,wy,e⟩ := mem_filter.mp hw
    exact mem_nbr.mpr ⟨(mem_abundant.mp (sub wt)).1,wy.symm,mem_singleton.mpr ((K.sym _ _).trans e)⟩
  have sum := sum_le_sum rows
  rw [sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at sum
  change N.card ≤ 80*b
  apply Nat.le_of_mul_le_mul_left _ (show 0 < T.card by omega)
  linarith only [sum,total,Nat.mul_le_mul_left N.card many.le]

end Rainbow.ChainRate
