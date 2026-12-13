import Rainbow.LongCore0

open Finset
namespace Rainbow
open Long Cuts ChainRate
variable {k p n s m A : ℕ}

/-- All counts are exact. The exception budget refers to edges, including
    all labels outside the set, not to the number of exceptional labels. -/
def Concentrated (p n : ℕ) (e : Fin k → ℕ) : Prop :=
  ∃ I : Finset (Fin k), I.card ≤ p ∧ 100*(∑ i ∈ Iᶜ, e i) ≤ n.choose 2

def Good (m k p N : ℕ) : Prop :=
  ∀ n ≥ N, ∀ e : Fin k → ℕ, (∑ i, e i) = n.choose 2 → Concentrated p n e →
    ∃ c : Fin n → Fin n → Fin k, Matches e c ∧ ¬ Graph.Copy c (range (2*m+1)) (loose m)

noncomputable def start (m k p : ℕ) := sInf {N | Good m k p N}

theorem original (m k N : ℕ) :
    Good m k k N ↔ Graph.Universal (range (2*m+1)) (loose m) k N := by
  constructor
  · intro h n hn e he
    obtain ⟨c,⟨a,b⟩,d⟩ := h n hn e he ⟨univ,by simp,by simp⟩
    exact ⟨c,a,b,d⟩
  intro h n hn e he _
  obtain ⟨c,a,b,d⟩ := h n hn e he
  exact ⟨c,⟨a,b⟩,d⟩

/-- Complete any disjoint small classes. The remaining edges are spread
    over at most p labels, with no assumption of divisibility. -/
theorem finance (a : ℕ → ℕ) (pp : 2 ≤ p) (pk : p ≤ k)
    (hn : 20*k ≤ n) (enough : 2*(s*m) ≤ k)
    (small : ∀ j < s, a j ≤ k) (room : 3*n^2 < p*A) :
    ∃ (e : Fin k → ℕ) (B : ℕ → Finset (Fin k)),
      (∑ i, e i) = n.choose 2 ∧ Concentrated p n e ∧
      (∀ i, e i ≤ A) ∧ ∀ j < s, (B j).card = m ∧ ∀ l ∈ B j, e l = a j := by
  obtain ⟨I,w,B,len,lim,_,g⟩ := places (m:=m) a (by omega) small
  let q := p/2
  have qp : 0 < q := by unfold q;omega
  have pq : p ≤ 3*q := by unfold q;omega
  obtain ⟨J,sub,card⟩ := exists_subset_card_eq (s:=Iᶜ) (n:=q)
    (by rw [card_compl,Fintype.card_fin,len];unfold q;omega)
  let E := n.choose 2 - ∑ i ∈ I, w i
  obtain ⟨T,ts,tc⟩ := exists_subset_card_eq (s:=J) (n:=E%q) (by rw [card];exact (Nat.mod_lt _ qp).le)
  have basic : 100*(∑ i ∈ I, w i) ≤ n.choose 2 := by
    have z := sum_le_sum lim
    rw [sum_const,smul_eq_mul,len] at z
    linarith only [z,Nat.mul_le_mul_right k enough,twice n,Nat.mul_le_mul_left n hn,
      Nat.mul_le_mul_left k hn,Nat.le_mul_of_pos_right n (show 0 < k by omega),Nat.zero_le (k*k)]
  have kA : k ≤ A := by
    by_contra! bad
    linarith only [room,Nat.mul_le_mul (pk.trans (show k ≤ n by omega)) (show A ≤ n by omega),
      Nat.zero_le (n*n)]
  have eq : E/q < A := by
    apply (Nat.div_lt_iff_lt_mul qp).mpr
    linarith only [room,Nat.mul_le_mul_right A pq,twice n,
      show E ≤ n.choose 2 from Nat.sub_le ..,Nat.zero_le n]
  let e := fun i => if i ∈ J then E/q + if i ∈ T then 1 else 0 else if i ∈ I then w i else 0
  have old (i) (hi : i ∈ I) : e i = w i :=
    (if_neg (show i ∉ J from fun b => (mem_compl.mp (sub b)) hi)).trans (if_pos hi)
  have rest : (∑ i ∈ Jᶜ, e i) = ∑ i ∈ I, w i := by
    rw [← sum_congr (s₁:=I) (s₂:=I) rfl old]
    symm
    apply sum_subset
    · exact fun _ h => mem_compl.mpr fun b => (mem_compl.mp (sub b)) h
    intro i hi no
    simp [e,mem_compl.mp hi,no]
  have main : (∑ i ∈ J, e i) = E := by
    calc
      _ = ∑ i ∈ J, (E/q + if i ∈ T then 1 else 0) :=
        sum_congr rfl fun i hi => if_pos hi
      _ = q*(E/q) + E%q := by
        rw [sum_add_distrib,sum_ite_mem,inter_eq_right.mpr ts]
        simp [card,tc]
      _ = E := Nat.div_add_mod _ _
  refine ⟨e,B,?_,⟨J,by rw [card];unfold q;omega,by rwa [rest]⟩,?_,?_⟩
  · rw [← sum_add_sum_compl J,main,rest]
    exact Nat.sub_add_cancel (by omega)
  · intro i
    unfold e
    split
    · split <;> omega
    split
    · exact (lim _ (by assumption)).trans kA
    exact Nat.zero_le _
  intro j hj
  obtain ⟨d,b,f⟩ := g j hj
  exact ⟨b,fun i hi => (old i (d hi)).trans (f i hi)⟩

lemma totalGroup {e : Fin k → ℕ} {c : Fin n → Fin n → Fin k}
    (mt : Matches e c) {B : Finset (Fin k)} {a : ℕ}
    (size : B.card = m) (fixed : ∀ i ∈ B, e i = a) :
    mass c univ B = 2*(m*a) := by
  rw [mass_sum,← size,← sum_const_nat fixed,mul_sum]
  exact sum_congr rfl fun i _ => mt.2 i

end Rainbow
