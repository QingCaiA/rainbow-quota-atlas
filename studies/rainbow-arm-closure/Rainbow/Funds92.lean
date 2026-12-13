import Rainbow.AnyBudget

open Finset
namespace Rainbow.Ranks

private lemma assign {C : Type*} [DecidableEq C] (m d : ℕ) (b : ℕ → ℕ)
    (r : ℕ) (I : Finset C) (size : I.card = r*m) (cap : ∀ i < r, b i ≤ d) :
    ∃ f : C → ℕ, (∀ x ∈ I, f x ≤ d) ∧
      ∀ i < r, ∃ B ⊆ I, B.card = m ∧ ∀ x ∈ B, f x = b i := by
  induction r generalizing I with
  | zero => exact ⟨fun _ => 0,fun _ _ => Nat.zero_le _,by simp⟩
  | succ r ih =>
    rw [Nat.succ_mul] at size
    obtain ⟨J,ji,jc⟩ := exists_subset_card_eq (s := I) (n:=r*m) (by omega)
    obtain ⟨f,bd,ok⟩ := ih J jc (fun i hi => cap i (by omega))
    refine ⟨fun x => if x ∈ J then f x else b r,?_,?_⟩
    · intro x _
      dsimp only
      split
      · exact bd x ‹_›
      exact cap r (by omega)
    intro i hi
    by_cases ir : i = r
    · subst i
      refine ⟨I \ J,sdiff_subset,by rw [card_sdiff ji];omega,fun x hx =>
        if_neg (mem_sdiff.mp hx).2⟩
    obtain ⟨B,bj,bs,eq⟩ := ok i (by omega)
    exact ⟨B,bj.trans ji,bs,fun x hx => (if_pos (bj hx)).trans (eq x hx)⟩

/-- Reserve m labels per scale and share the rest as evenly as possible. -/
theorem allocate (k n m d r : ℕ) (b : ℕ → ℕ)
    (hk : 1 ≤ k) (hn : 2*k ≤ n) (hd : d ≤ k) (hm : 2*(r*m) ≤ k)
    (cap : ∀ i < r, b i ≤ d) :
    ∃ w : Fin k → ℕ, (∑ i, w i) = n.choose 2 ∧ (∀ i, w i ≤ n^2/k+1) ∧
      ∀ i < r, ∃ B : Finset (Fin k), B.card = m ∧ ∀ x ∈ B, w x = b i := by
  obtain ⟨I,_,hc⟩ := exists_subset_card_eq (s := (univ : Finset (Fin k))) (n:=r*m) (by simp;omega)
  obtain ⟨f,bd,ok⟩ := assign m d b r I hc cap
  let E := n.choose 2 - ∑ x ∈ I, f x
  let q := k-r*m
  have hq : 0 < q := by unfold q;omega
  have hqk : k ≤ 2*q := by unfold q;omega
  have hC : Iᶜ.card = q := by rw [card_compl,Fintype.card_fin,hc]
  obtain ⟨S,hS,hcard⟩ := exists_subset_card_eq (s:=Iᶜ) (n:=E%q) (by rw [hC];exact (Nat.mod_lt _ hq).le)
  have pay : r*m*d ≤ n.choose 2 := by
    rw [Nat.choose_two_right,Nat.le_div_iff_mul_le (by decide : 0 < 2),mul_right_comm]
    exact Nat.mul_le_mul (by omega) (by omega)
  have affordable : (∑ x ∈ I, f x) ≤ n.choose 2 := by
    apply le_trans (sum_le_sum bd)
    simpa only [sum_const,smul_eq_mul,hc] using pay
  have hsmall : d ≤ n^2/k := by
    rw [Nat.le_div_iff_mul_le hk, sq]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hlarge : E/q ≤ n^2/k := by
    rw [Nat.le_div_iff_mul_le hk]
    calc
      _ ≤ (E/q)*(2*q) := Nat.mul_le_mul_left _ hqk
      _ = 2*(q*(E/q)) := by ring
      _ ≤ 2*E := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
      _ ≤ 2*(n*(n-1)/2) := by
        rw [← Nat.choose_two_right]
        exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ ≤ n*(n-1) := Nat.mul_div_le _ _
      _ ≤ n^2 := by rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  let w := fun i => if i ∈ I then f i else E/q + if i ∈ S then 1 else 0
  have eq : ∀ i ∈ I, w i = f i := fun i hi => if_pos hi
  have hrest : (∑ i ∈ Iᶜ, w i) = E := by
    calc
      _ = ∑ i ∈ Iᶜ, (E/q + if i ∈ S then 1 else 0) :=
        sum_congr rfl fun i hi => if_neg (mem_compl.mp hi)
      _ = q*(E/q) + E%q := by
        rw [sum_add_distrib, sum_ite_mem, inter_eq_right.mpr hS]
        simp [hC, hcard]
      _ = E := Nat.div_add_mod _ _
  refine ⟨w,?_,?_,?_⟩
  · have same : ∑ i ∈ I, w i = ∑ i ∈ I, f i := sum_congr rfl eq
    rw [← sum_add_sum_compl I,same,hrest]
    exact Nat.add_sub_of_le affordable
  · intro i
    by_cases hi : i ∈ I
    · rw [eq i hi]; exact (bd i hi).trans (by omega)
    simp only [w,if_neg hi]
    split <;> omega
  intro i hi
  obtain ⟨B,bi,l,e⟩ := ok i hi
  exact ⟨B,l,fun x hx => (eq x (bi hx)).trans (e x hx)⟩

end Rainbow.Ranks

