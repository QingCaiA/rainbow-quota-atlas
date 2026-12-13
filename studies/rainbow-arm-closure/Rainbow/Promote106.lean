import Rainbow.Board92
import Rainbow.Relay92

open Finset
namespace Rainbow.Crossing
open Ranks
open Long (Supply)
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {c : V → V → C} {S T U : Finset V} {B F : Finset C}
  {b A h L r : ℕ} {v : V}

lemma shorter (sym : ∀ v w, c v w = c w v) (use : Supply c S v (r+1) h) :
    Supply c S v r h := by
  intro U F u f vu
  obtain ⟨w,Y,D,p,a,k⟩ := use U F u f vu
  cases p.reverse sym with
  | @step _ _ z x _ R P _ _ tail _ _ _ =>
    exact ⟨z,R,P,tail.reverse sym,
      a.mono_left (Subset.trans (subset_insert ..) (subset_insert ..)),
      k.mono_left subset_union_right⟩

/-- Large column degree to strong roots creates a root at the column itself. -/
theorem promote (cap : Caps c S B b A) (hr : 1 ≤ r) (hv : v ∈ S)
    (inside : T ⊆ nbr c S B v)
    (high : ∀ y ∈ T, Supply c S y r (L+6))
    (many : width L*b < T.card) : Supply c S v r L := by
  intro U F u f v0
  obtain ⟨Y,sub,g⟩ := fan cap hv inside many
  obtain ⟨Z,p,hit⟩ := shade cap hv g.2.1 F
  have big := g.2.2.2
  obtain ⟨y,hy,out⟩ := not_subset.mp (show ¬ Y ⊆ U ∪ Z from by
    intro incl
    have top := (card_le_card incl).trans (card_union_le ..)
    linarith only [big,top,u,p,Nat.mul_le_mul_right b f,cap.pos,Nat.zero_le (L*L*b),
      Nat.le_mul_of_pos_right L cap.pos,Nat.zero_le L])
  simp only [mem_union,not_or] at out
  obtain ⟨X,D,q,a,t⟩ := leaf hv (g.2.1 hy) (g.2.2.1 y hy) (X:=U) (F:=F)
    (by omega) (by omega) v0 out.1 (fun j => out.2 (hit y hy j))
  have arm := high y (sub hy)
  rw [← Nat.sub_add_cancel hr] at arm
  have := q.count
  have z := continueAt q (shorter cap.sym arm) (X:=U) (F:=F) (by omega) (by omega) a t
  rwa [show 1+(r-1)=r by omega] at z

end Rainbow.Crossing
