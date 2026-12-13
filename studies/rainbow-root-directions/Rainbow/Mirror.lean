import Rainbow.Parts
import Rainbow.LongCore3
import Mathlib.Data.Finset.Max

open Finset
namespace Rainbow.Cascade
open Cuts Nested Long
variable {k z u v s a h x N M H : ℕ} {w : ℕ → ℕ}

lemma splitPieces (hk : 1 ≤ k) (hs : 0 < s)
    (U : Finset ℕ) (g : Money k) (tot : (∑ i, g i) = U.card*s)
    (few : (Rectangle.live g).card ≤ U.card) :
    ∃ (d : ℕ → ℕ) (b c : ℕ → Fin k),
      (∀ i ∈ U, s-d i ≤ d i ∧ d i ≤ s) ∧
      ∀ l, g l = ∑ i ∈ U, ((if l=b i then d i else 0) + (if l=c i then s-d i else 0)) := by
  induction U using Finset.induction_on generalizing g with
  | empty =>
    refine ⟨fun _ => 0,fun _ => ⟨0,hk⟩,fun _ => ⟨0,hk⟩,by simp,fun l => ?_⟩
    have := single_le_sum (f:=g) (fun _ _ => Nat.zero_le _) (mem_univ l)
    rw [card_empty,zero_mul] at tot
    rw [sum_empty]
    omega
  | @insert i U hi ih =>
    rw [card_insert_of_not_mem hi] at tot few
    obtain ⟨j,l,t,f,ts,sum,cnt,m⟩ := Rectangle.debit hs tot few
    obtain ⟨d,b,c,size,pay⟩ := ih f sum cnt
    have one : ∃ a : ℕ, ∃ y z : Fin k, (s-a ≤ a ∧ a ≤ s) ∧
        ∀ q, g q = f q + ((if q=y then a else 0) + (if q=z then s-a else 0)) := by
      by_cases e : s-t ≤ t
      · exact ⟨t,j,l,⟨e,ts⟩,fun q => by rw [m,add_assoc]⟩
      exact ⟨s-t,l,j,by omega,fun q => by rw [m,show s-(s-t)=t by omega,add_assoc,add_comm
        (if q=j then t else 0)]⟩
    obtain ⟨r,y,z,sz,eq⟩ := one
    refine ⟨Function.update d i r,Function.update b i y,Function.update c i z,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|e
      · simpa using sz
      simpa [Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ e))] using size j e
    intro q
    rw [eq,pay,sum_insert hi,add_comm]
    simp only [Function.update_self]
    congr 1
    apply sum_congr rfl
    intro j hj
    simp [Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ hj))]

lemma prepay (hk : 1 ≤ k) (U : Finset ℕ) (e : Money k)
    (total : (∑ i, e i) = H + U.card*M) (room : k*M ≤ H) :
    ∃ (f : Money k) (q : ℕ → Fin k), (∑ i, f i) = H ∧
      ∀ i, e i = f i + ∑ j ∈ U, if i=q j then M else 0 := by
  induction U using Finset.induction_on generalizing e with
  | empty => exact ⟨e,fun _ => ⟨0,hk⟩,by simpa using total,by simp⟩
  | @insert j U hj ih =>
    rw [card_insert_of_not_mem hj,Nat.succ_mul] at total
    have ge : ∃ i, M ≤ e i := by
      by_cases a : M = 0
      · exact ⟨⟨0,hk⟩,by omega⟩
      obtain ⟨i,hi⟩ := afford (e:=e) (d:=M) (by omega)
      exact ⟨i,by omega⟩
    obtain ⟨i,p⟩ := ge
    obtain ⟨f,q,sz,eq⟩ := ih (spend e i M) (by have := spent p;omega)
    refine ⟨f,Function.update q j i,sz,fun l => ?_⟩
    have b := refund p l
    rw [eq] at b
    rw [sum_insert hj,Function.update_self,← b,add_assoc,add_comm (if l=i then M else 0)]
    congr 1
    congr 1
    apply sum_congr rfl
    intro y hy
    rw [Function.update_of_ne (show y ≠ j from fun a => hj (a ▸ hy))]

/- Reflections are inserted from the outside of the list inwards.
    The common charge M does not depend on the selected split or its rank. -/
set_option maxHeartbeats 1500000 in
theorem reflectRows (U : Finset ℕ) (d : ℕ → ℕ) (b c q : ℕ → Fin k)
    (allowed : ∀ t ≤ s, ∃ i, t = w i) (fit : s ≤ u)
    (size : ∀ i ∈ U, s-d i ≤ d i ∧ d i ≤ s)
    (bound : ∀ i ∈ U, d i ≤ a)
    (price : M+s+1 = 2*(u+z+U.card))
    {f : Money k} (p : Ledger w u v s a z f) :
    ∃ l, (∀ t, t ≤ a → (∀ i ∈ U, t ≤ s-d i) → t ≤ l) ∧
      Ledger w u v s l (z+2*U.card) (fun t => f t +
        (∑ i ∈ U, ((if t=b i then d i else 0) + (if t=c i then s-d i else 0))) +
        ∑ i ∈ U, if t=q i then M else 0) := by
  induction U using Finset.strongInductionOn generalizing z a f with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl|ne
    · exact ⟨a,fun _ l _ => l,by simpa using p⟩
    obtain ⟨i,hi,great⟩ := exists_max_image U d ne
    let T := U.erase i
    have sub : T ⊆ U := erase_subset ..
    have len : T.card+1 = U.card := card_erase_add_one hi
    have di := size i hi
    have p' := p.step (bound i hi) (allowed _ di.2) (b i) (q i)
    obtain ⟨l,lo,p''⟩ := ih T (erase_ssubset hi) (fun _ e => size _ (sub e))
      (fun _ e => great _ (sub e)) (by omega) p'
    have lt : s-d i ≤ l := by
      apply lo _ di.1
      intro j hj
      exact Nat.sub_le_sub_left (great j (sub hj)) _
    have added := p''.step lt (allowed _ (Nat.sub_le ..)) (c i) (q i)
    refine ⟨s-d i,fun _ _ ht => ht i hi,?_⟩
    rw [show z+2*U.card=z+1+2*T.card+1 by omega]
    convert added using 1
    funext t
    rw [← sum_erase_add U _ hi,← sum_erase_add U (fun i => if t=q i then M else 0) hi]
    unfold T at *
    by_cases tq : t=q i <;> simp only [tq,if_true,if_false] <;> omega

end Rainbow.Cascade
