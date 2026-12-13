import Rainbow.Board92
import Rainbow.Pairs92
import Rainbow.Params92

open Finset Filter
namespace Rainbow.Ranks
open Long (Run Supply Clear Gate)
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T X Y Z : Finset V} {B D F P Q : Finset C} {c : V → V → C}
  {v w z : V} {b A h a t r i j s d L k n m x M : ℕ}

/-- Every pair of half-sized subsets survives endpoint-specific prohibitions. -/
def Linked (c : V → V → C) (S : Finset V) (h : ℕ) (X Y : Finset V) :=
  ∀ A ⊆ X, ∀ B ⊆ Y, X.card ≤ 2*A.card → Y.card ≤ 2*B.card →
    ∀ (U : V → Finset V) (F : V → Finset C), (∀ v, (U v).card ≤ h ∧ (F v).card ≤ h) →
      ∃ v ∈ A, ∃ w ∈ B, w ∉ U v ∧ v ∉ U w ∧
        ∃ i, Port c S h v w i ∧ (i ∉ F v ∨ i ∉ F w)

lemma Linked.symm (p : Linked c S h X Y) (sc : ∀ u v, c u v = c v u) : Linked c S h Y X := by
  intro A ay B bx a b U F sz
  obtain ⟨v,hv,w,hw,u,l,i,g,k⟩ := p B bx A ay b a U F sz
  exact ⟨w,hw,v,hv,l,u,i,g.reverse sc,k.symm⟩

lemma Board.hit (o : Board c S m L h) {H : ℕ} {i : C} (hh : h ≤ H)
    (le : o.rank v ≤ o.rank w) (out : w ∉ o.U v) (p : Port c S H v w i) : i ∈ o.f v := by
  by_contra ne
  obtain ⟨n,a,b⟩ := p.2 (o.U v) (o.f v) ((o.sz v).1.trans hh)
    ((o.sz v).2.trans hh) (o.out v) out ne
  exact o.block v w le n a b

lemma Linked.diff (sc : ∀ u v, c u v = c v u) (p : Linked c S h X Y)
    (o : Board c S m L a) (ah : a ≤ h)
    (rx : ∀ v ∈ X, o.rank v = i) (ry : ∀ v ∈ Y, o.rank v = j) : i ≠ j := by
  rintro rfl
  obtain ⟨v,hv,w,hw,u,l,_,g,k⟩ := p X Subset.rfl Y Subset.rfl (by omega) (by omega) o.U o.f
    (fun v => ⟨(o.sz v).1.trans ah,(o.sz v).2.trans ah⟩)
  have e := (rx _ hv).trans (ry _ hw).symm
  exact k.elim (fun n => n (o.hit ah e.le u g))
    (fun n => n (o.hit ah e.ge l (g.reverse sc)))

def Group (c : V → V → C) (S : Finset V) (r x h i : ℕ) (X : Finset V) :=
  X ⊆ S ∧ 2*(width h*quota r x i) ≤ X.card ∧
  ∃ B, Caps c S B (bulk r x) (ceiling r x) ∧
    (∀ j ∈ B, mass c S {j} ≤ 2*quota r x (i+1)) ∧
    ∀ v ∈ X, width h*bulk r x < (nbr c S B v).card

lemma Group.link (px : 1 ≤ x) (hr : 2 ≤ r) (hp : 1 ≤ h) (a : Group c S r x h i X)
    (b : Group c S r x h j Y) (ij : i < j) : Linked c S h X Y := by
  obtain ⟨xs,nx,D,k,tiny,wd⟩ := a
  obtain ⟨ys,ny,B,g,_,wb⟩ := b
  intro A ax E ey sa se U F sz
  by_contra! bad
  have ap : 0 < quota r x (i+1) := by unfold quota;positivity
  have tp : 0 < quota r x i := by unfold quota;positivity
  have ar : ceiling r x ≤ quota r x i*quota r x (i+1) := by
    unfold ceiling quota;rw [← pow_add];exact Nat.pow_le_pow_right px (by omega)
  have bd : ceiling r x ≤ quota r x (i+1)*bulk r x := by
    unfold ceiling quota bulk;rw [← pow_add];exact Nat.pow_le_pow_right px (by omega)
  have le : width h*quota r x (i+1) ≤ width h*quota r x j :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right px (by omega))
  exact paired (U:=U) (F:=F) g k tiny hp ap tp ar bd (ax.trans xs) (ey.trans ys) sz
    (fun v hv w hw a b i p => bad v hv w hw a b i p)
    (fun w hw => wb _ (ey hw)) (fun v hv => wd _ (ax hv)) (by omega) (by omega)

structure Ladder (c : V → V → C) (S : Finset V) (r h : ℕ) {L a : ℕ}
    (o : Board c S (r+1) L a) where
  z : V
  pos : 1 ≤ o.rank z
  team : ℕ → Finset V
  alive : ∀ i, 1 ≤ i → i ≤ r → (team i).Nonempty
  atRank : ∀ i, 1 ≤ i → i ≤ r → ∀ v ∈ team i, o.rank v = i
  close : ∀ i, 1 ≤ i → i ≤ r → ∀ v ∈ team i, v ∉ o.U z ∧ ∃ j, Port c S h z v j
  link : ∀ i, 1 ≤ i → i < r → Linked c S h (team i) (team (i+1))

end Rainbow.Ranks
