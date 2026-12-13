import Rainbow.Relay92

/-! Access from a fixed anchor to rows in a coarser palette. -/

open Finset
namespace Rainbow.Ranks
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T Y : Finset V} {B D : Finset C} {c : V → V → C}
  {b d A h a : ℕ}

/-- Even after choosing a fan to avoid prescribed columns, its centre
    supplies a single triangle against the full budget. -/
lemma Fans.firm {v : V} (g : Fans c S D v Y b h) (H : Caps c S D b A) :
    Long.Supply c S v 1 h := by
  intro U F u f v0
  have hv := g.1
  obtain ⟨Z,p,hit⟩ := shade H hv g.2.1 F
  have many := g.2.2.2
  obtain ⟨y,hy,out⟩ := not_subset.mp (show ¬ Y ⊆ U ∪ Z from by
    intro sub
    have top := (card_le_card sub).trans (card_union_le ..)
    linarith only [many,top,u,p,Nat.mul_le_mul_right b f,H.pos,Nat.zero_le (h*h*b),
      Nat.le_mul_of_pos_right h H.pos,Nat.zero_le h])
  simp only [mem_union,not_or] at out
  exact ⟨y,leaf hv (g.2.1 hy) (g.2.2.1 y hy) (by omega) (by omega) v0 out.1
    (fun j => out.2 (hit y hy j))⟩

lemma near {z : V} (H : Caps c S B b A) (K : Caps c S D d A)
    (g : Fans c S D z Y d h)
    (tiny : ∀ i ∈ D, mass c S {i} ≤ 2*a) (budget : A ≤ a*d) (sub : T ⊆ S)
    (wide : ∀ w ∈ T, width h*b < (nbr c S B w).card)
    (side : ∀ w ∈ T, ∀ y ∈ Y, 4*(nbr c S B y).card ≤ (nbr c S B w).card)
    (db : d ≤ b) (hp : 1 ≤ h)
    (no : ∀ w ∈ T, z ≠ w ∧ ¬∃ i, Port c S h z w i) : T.card ≤ 3*a := by
  apply limited H K g tiny budget sub
    (fun w hw => lt_of_le_of_lt (Nat.mul_le_mul_right b (width_floor h)) (wide w hw))
    (fun w hw => .inr (side w hw)) db (F:=∅) (by rw [card_empty]; omega)
  intro w hw
  exact ⟨(no w hw).1,∅,Subset.rfl,by simp,fun i p => ((no w hw).2 ⟨i,p⟩).elim⟩

end Rainbow.Ranks
