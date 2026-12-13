import Rainbow.Shapes110
import Rainbow.Tail

open Finset
namespace Rainbow.Directions
open Packing

variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T A B : Finset V} {F P I J : Finset C} {c : V → V → C}
  {k n m x r d h : ℕ} {p : Pattern} {b : Bool}

inductive Copies (c : V → V → C) (S : Finset V) (p : Pattern) :
    ℕ → Finset V → Finset C → Prop
  | empty : Copies c S p 0 ∅ ∅
  | add {i A B I J} : Copies c S p i A I → Copy c S p B J →
      Disjoint A B → Disjoint I J → Copies c S p (i+1) (A ∪ B) (I ∪ J)

lemma Copies.size (g : Copies c S p m T P) : T.card ≤ p.h*m ∧ P.card ≤ p.h*m := by
  induction g with
  | empty => simp
  | @add i A B I J _ a _ _ ih =>
    have := a.size
    have := card_union_le A B
    have := card_union_le I J
    rw [Nat.mul_succ]
    constructor <;> omega

lemma Copies.hit (g : Copies c S p m T P) (valid : Valid p) (allow : b = true → p.double = true)
    (cover : ∀ Y Q, Piece c S p.r b Y Q → ¬Disjoint Q F) : m ≤ (P ∩ F).card := by
  induction g with
  | empty => simp
  | @add i A B I J _ a _ dis ih =>
    obtain ⟨Y,Q,t,sub⟩ := a.core valid allow
    obtain ⟨j,m,u⟩ := not_disjoint_iff.mp (cover _ _ t)
    have inc : insert j (I ∩ F) ⊆ (I ∪ J) ∩ F := insert_subset
      (mem_inter.mpr ⟨mem_union_right _ (sub m),u⟩) (inter_subset_inter subset_union_left Subset.rfl)
    have out : j ∉ I ∩ F := fun g => disjoint_left.mp dis (mem_inter.mp g).1 (sub m)
    have := card_le_card inc
    rw [card_insert_of_not_mem out] at this
    omega

noncomputable def Mode (p : Pattern) (m : ℕ) := p.double && decide (2 ≤ m)
noncomputable def power (p : Pattern) (m : ℕ) := exponent (Mode p m) p.r
noncomputable def unit (p : Pattern) := fee p.r p.h*(p.h+1)

lemma rate (p : Pattern) (m : ℕ) :
    1 ≤ fee p.r p.h ∧ initial p.r p.h ≤ unit p ∧ 1 ≤ unit p ∧
    (2*p.r+1 ≤ power p m) ∧ power p m ≤ 2*p.r+2 := by
  obtain ⟨a,b,h⟩ := fees p.r p.h
  have u : fee p.r p.h ≤ unit p := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  unfold power exponent
  split <;> exact ⟨by omega,by omega,by omega,by omega,by omega⟩

variable {e : Fin k → ℕ} {g : Fin n → Fin n → Fin k}
  {W : Finset (Fin n)} {G : Finset (Fin k)}

theorem greedy (valid : Valid p) (common : Shared p.r p.h n x e) (mt : Matches e g)
    (loss : fee p.r p.h*(n-W.card+p.h*m)*x^p.r ≤ k)
    (col : fee p.r p.h*(G.card+(p.h+1)*m)*x^(2*p.r+1) ≤ k)
    (edges : p.double = true → 1 ≤ m →
      fee p.r p.h*(G.card+p.h*(m-1))*x^(2*p.r+2) ≤ k) :
    ∃ T P, Copies g W p m T P ∧ Disjoint P G := by
  induction m with
  | zero => exact ⟨_,_,.empty,disjoint_empty_left _⟩
  | succ m ih =>
    rw [Nat.mul_succ] at loss col
    obtain ⟨T,P,a,dis⟩ := ih
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))).trans loss)
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))).trans col)
      (fun d _ => (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _))).trans (edges d (by omega)))
    have sz := a.size
    have enough : n-(W \ T).card ≤ n-W.card+(p.h*m+p.h) := by
      have := card_sdiff_add_card_inter W T
      have := card_le_card (show W ∩ T ⊆ T from inter_subset_right)
      omega
    have pigments : (G ∪ P).card ≤ G.card+p.h*m := (card_union_le ..).trans
      (Nat.add_le_add_left sz.2 _)
    obtain ⟨big,turn⟩ := common g mt p.r le_rfl (by have := valid.1;omega) (W \ T) (G ∪ P)
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ enough)).trans loss)
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by
        rw [Nat.add_mul,one_mul];omega))).trans col)
    have many : (pool g (W \ T) (G ∪ P) p.h p.r).Nonempty := by
      by_contra no
      rw [not_nonempty_iff_eq_empty.mp no] at big
      simp at big
    obtain ⟨Y,Q,h,f⟩ := assemble valid many (fun d => turn valid.1
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ pigments)).trans (edges d (by omega))))
    obtain ⟨sub,j⟩ := h.lift sdiff_subset
    exact ⟨_,_,.add a j (disjoint_left.mpr fun _ l r => (mem_sdiff.mp (sub r)).2 l)
      (disjoint_union_right.mp f).2.symm,disjoint_union_left.mpr ⟨dis,(disjoint_union_right.mp f).1⟩⟩

theorem batch (valid : Valid p) (common : Shared p.r p.h n x e) (mt : Matches e g)
    (xp : 1 ≤ x) (pay : unit p*m*x^power p m ≤ k) :
    ∃ T P, Copies g univ p m T P := by
  have le := (rate p m).2.2.2.1
  unfold unit at pay
  rw [mul_assoc (fee ..)] at pay
  have cheap (z i : ℕ) (a : z ≤ (p.h+1)*m) (b : i ≤ power p m) :
      fee p.r p.h*z*x^i ≤ k :=
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ a) (Nat.pow_le_pow_right xp b)).trans pay
  obtain ⟨T,P,u,_⟩ := greedy (W:=univ) (G:=∅) (m:=m) valid common mt
    (cheap _ _ (by simp [add_mul]) (by omega)) (cheap _ _ (by simp) le)
    (fun h pm => by
      rcases pm.eq_or_lt with one|two
      · simp [← one]
      apply cheap
      · simp only [card_empty,zero_add]
        exact Nat.mul_le_mul (by omega) (by omega)
      simp [power,Mode,exponent,h,show 2 ≤ m by omega])
  exact ⟨_,_,u⟩

end Rainbow.Directions
