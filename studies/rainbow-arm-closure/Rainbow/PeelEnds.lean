import Rainbow.Fork
import Rainbow.Roots
import Rainbow.Harmonic

/-! Charge full host degrees while peeling only available roots. -/
open Finset
namespace Rainbow.ChainRate
variable {V C : Type*} [DecidableEq V] [DecidableEq C] {c : V → V → C}
  {S Y Z T : Finset V} {D : Finset C} {h b A a : ℕ}

lemma no_three (hh : 3 ≤ h) (bad : ¬ Fork c S h)
    (sub : T ⊆ abundant c S h) (sym : ∀ x y, c x y = c y x) :
    ¬ RingIn c T ∅ 3 := by
  rintro ⟨f,cl,inj,col,m⟩
  have x := mem_abundant.mp (sub (m 0 (by decide)).1)
  have y := mem_abundant.mp (sub (m 1 (by decide)).1)
  have z := mem_abundant.mp (sub (m 2 (by decide)).1)
  have vx {i j : ℕ} (hi : i < 3) (hj : j < 3) (ne : i ≠ j) : f i ≠ f j :=
    fun e => ne (inj (mem_range.mpr hi) (mem_range.mpr hj) e)
  have ce {i j : ℕ} (hi : i < 3) (hj : j < 3) (ne : i ≠ j) :
      c (f i) (f (i+1)) ≠ c (f j) (f (j+1)) :=
    fun e => ne (col (mem_range.mpr hi) (mem_range.mpr hj) e)
  have eq : c (f 0) (f 2) = c (f 2) (f (2+1)) := by rw [cl,sym]
  have r := rigid hh bad x.1 x.2 y.2 y.1 z.1
    (vx (by decide) (by decide) (by decide)) (vx (by decide) (by decide) (by decide))
    (vx (by decide) (by decide) (by decide)) (by rw [eq];exact ce (i:=0) (j:=2) (by decide) (by decide) (by decide)) (ce (i:=0) (j:=1) (by decide) (by decide) (by decide))
  exact ce (i:=2) (j:=1) (by decide) (by decide) (by decide) (eq.symm.trans r)

lemma cheap_end (H : Caps c S D b A) (hh : 3 ≤ h) (bad : ¬ Fork c S h)
    (tiny : ∀ i ∈ D, mass c S {i} ≤ 2*a) (ap : 1 ≤ a)
    (sub : T ⊆ abundant c S h) (big : 16*a < T.card) :
    ∃ v ∈ T, T.card * (nbr c S D v).card ≤ 32*A := by
  obtain ⟨v,hv,i,_,star⟩ := big_star (s := T.card/8) (t := 0)
    H.sym (no_three hh bad sub H.sym) le_rfl Subset.rfl (fun _ _ => by simp [nbr])
    (by norm_num;omega)
  let R := nbr c T {i} v
  let N := nbr c S D v
  obtain ⟨vs,rv⟩ := mem_abundant.mp (sub hv)
  have ts : T ⊆ S := fun _ hx => (mem_abundant.mp (sub hx)).1
  have ni : i ∉ D := by
    intro hi
    have small : (nbr c T {i} v).card ≤ a :=
      (card_le_card (filter_subset_filter _ ts)).trans (degree_bound H.sym vs (tiny _ hi))
    omega
  have per (y) (hy : y ∈ N) :
      R.card ≤ (nbr c S {c v y} y).card + (nbr c S {i} y).card := by
    obtain ⟨ys,vy,dy⟩ := mem_nbr.mp hy
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro z hz
    obtain ⟨zt,vz,zi⟩ := mem_nbr.mp hz
    have d : c v z ≠ c v y := fun e => ni ((e.symm.trans (mem_singleton.mp zi)) ▸ dy)
    have zy : z ≠ y := fun e => d (congrArg (c v) e)
    by_cases same : c v y = c z y
    · exact mem_union_left _ (mem_nbr.mpr ⟨ts zt,zy.symm,mem_singleton.mpr
        ((H.sym y z).trans same.symm)⟩)
    have eq : c v z = c z y := by
      by_contra e
      exact same (rigid hh bad vs rv (mem_abundant.mp (sub zt)).2 (ts zt) ys vz vy zy d e)
    exact mem_union_right _ (mem_nbr.mpr ⟨ts zt,zy.symm,mem_singleton.mpr
      ((H.sym y z).trans (eq.symm.trans (mem_singleton.mp zi)))⟩)
  have cnt := sum_le_sum per
  rw [sum_add_distrib,sum_const,smul_eq_mul] at cnt
  have small : (∑ y ∈ N, (nbr c S {c v y} y).card) ≤ N.card*a := by
    rw [← sum_const_nat (s := N) (f := fun _ => a) (fun _ _ => rfl)]
    exact sum_le_sum fun _ hy =>
      degree_bound H.sym (mem_nbr.mp hy).1 (tiny _ (mem_nbr.mp hy).2.2)
  have cost : (∑ y ∈ N, (nbr c S {i} y).card) ≤ 2*A := by
    apply le_trans (sum_le_sum_of_subset (show N ⊆ S from filter_subset _ _))
    rw [← mass_rows]
    exact H.all i
  change T.card/8 < R.card at star
  exact ⟨v,hv,show T.card*N.card ≤ 32*A by
    linarith only [cnt,small,cost,Nat.mul_le_mul_left N.card (show T.card + 16*a ≤ 16*R.card by omega)]⟩

theorem peel_ends (H : Caps c S D b A) (hh : 3 ≤ h) (bad : ¬ Fork c S h)
    (tiny : ∀ i ∈ D, mass c S {i} ≤ 2*a) (ap : 1 ≤ a)
    (sub : T ⊆ abundant c S h) :
    ∃ U ⊆ T, U.card ≤ 16*a ∧
      ((∑ v ∈ T, (nbr c S D v).card : ℕ) : ℝ) ≤
        ((∑ v ∈ U, (nbr c S D v).card : ℕ) : ℝ) + 32*A*(1+Real.log T.card) := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases e : T.card ≤ 16*a
    · have z : 0 ≤ Real.log T.card := by
        by_cases f : T.card = 0
        · simp [f]
        exact Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero f)
      exact ⟨T,Subset.rfl,e,le_add_of_nonneg_right (by positivity)⟩
    obtain ⟨v,hv,cost⟩ := cheap_end H hh bad tiny ap sub (by omega)
    obtain ⟨U,ut,nu,paid⟩ := ih (T.erase v) (erase_ssubset hv) ((erase_subset v T).trans sub)
    refine ⟨U,ut.trans (erase_subset ..),nu,?_⟩
    have step := card_erase_add_one hv
    have inc := log_increment T.card (T.erase v).card (nbr c S D v).card (32*A)
      (by exact_mod_cast (show 0 < (T.erase v).card by omega)) (by exact_mod_cast step)
      (by positivity) (by exact_mod_cast cost)
    rw [← add_sum_erase T _ hv,Nat.cast_add]
    linarith only [inc,paid]

end Rainbow.ChainRate
