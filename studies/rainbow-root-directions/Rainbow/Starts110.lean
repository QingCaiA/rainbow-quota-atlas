import Rainbow.Law110
open Finset
namespace Rainbow.Directions
open Packing Long
variable {n k x r m : ℕ} {p : Pattern}

lemma runColours {c : Fin n → Fin n → Fin k} {S T P v w}
    (g : Run c S r v w T P) : P.card = 3*r := by
  induction g with
  | nil => simp
  | @step i u v y w A I _ b _ _ _ d ih =>
    have l : (ink c u v y).card = 3 := by
      have a : c u v ≠ c u y := b.spokes
      have e : c u v ≠ c v y := b.first
      have f : c u y ≠ c v y := b.second
      unfold ink
      rw [card_insert_of_not_mem (by simp [a,e]),card_insert_of_not_mem (by simp [f]),card_singleton]
    rw [card_union_of_disjoint d,l,ih]
    omega

theorem existsStart (valid : Valid p) (mp : 1 ≤ m) (hk : 1 ≤ k) :
    IsLeast {b | Works p m k b} (threshold p m k) := by
  have hr := valid.1
  by_cases big : 4 ≤ k
  · let x := Nat.sqrt k
    have a := Nat.sqrt_le' k
    have b := Nat.lt_succ_sqrt' k
    have pos : 2 ≤ x := by
      by_contra! h
      have : x+1 ≤ 2 := by omega
      exact (not_lt_of_ge big) (b.trans_le (Nat.pow_le_pow_left this 2))
    have hi : k ≤ x^(2*2+1) := by
      apply b.le.trans
      calc
        (x+1)^2 ≤ (2*x)^2 := Nat.pow_le_pow_left (by omega) _
        _ ≤ x^(2*2+1) := by
          rw [mul_pow,show 2*2+1=3+2 by decide,pow_add]
          exact Nat.mul_le_mul_right _ ((by decide : 2^2 ≤ 2^3).trans (Nat.pow_le_pow_left pos _))
    apply least (N:=(8*2+12)*k*x)
    intro n hn e he
    obtain ⟨c,mt,avoid⟩ := Cascade.deepUpper (r:=2) le_rfl (m:=2*p.r) (by omega)
      (by omega : 1 ≤ x) a hi n hn e he ⟨univ,by simp,by simp⟩
    refine ⟨c,mt,fun _ _ g => ?_⟩
    cases g with
    | empty => omega
    | add _ h _ _ =>
      obtain ⟨_,_,part,_⟩ := h.core valid (b:=false) (by simp)
      cases part with
      | one twin =>
        obtain ⟨_,_,run⟩ := twin.run mt.1
        exact avoid (copy mt.1 run le_rfl).copy
  apply least (N:=1)
  intro n _ e he
  obtain ⟨c,mt⟩ := any_budget hk e he
  refine ⟨c,mt,fun _ _ g => ?_⟩
  cases g with
  | empty => omega
  | add _ h _ _ =>
    obtain ⟨_,I,part,_⟩ := h.core valid (b:=false) (by simp)
    cases part with
    | one twin =>
      obtain ⟨_,_,run⟩ := twin.run mt.1
      have i : I.card ≤ k := by simpa using card_le_univ I
      have := runColours run
      omega

end Rainbow.Directions
