import Rainbow.Run
import Rainbow.Register

open Finset Filter
namespace Rainbow.Ranks
open Long (Run Supply Clear Gate)
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T X Y Z : Finset V} {B D F P Q : Finset C} {c : V → V → C}
  {v w z : V} {b A h a t r i j s d L k n m : ℕ}

/-- An initial segment of robust lengths. The budget decreases by six per step. -/
def Able (c : V → V → C) (S : Finset V) (h : ℕ) (v : V) (i : ℕ) :=
  ∀ j, 1 ≤ j → j ≤ i → Supply c S v j (h-6*j)

structure Board (c : V → V → C) (S : Finset V) (r L h : ℕ) where
  rank : V → ℕ
  U : V → Finset V
  f : V → Finset C
  lt : ∀ x, rank x < r
  sz : ∀ x, (U x).card ≤ h ∧ (f x).card ≤ h
  out : ∀ x, x ∉ U x
  first : ∀ x, Supply c S x 1 h → 1 ≤ rank x
  arm : ∀ x, 1 ≤ rank x → Supply c S x (rank x) L
  block : ∀ x y, rank x ≤ rank y → ∀ l, l = 1 ∨ l = 2 → ¬ Clear c S l x y (U x) (f x)

lemma continueAt (p : Run c S n v w T P) (g : Supply c S w m h)
    (tn : T.card + X.card ≤ h) (pn : P.card + F.card ≤ h)
    (tx : Disjoint T X) (pf : Disjoint P F) :
    ∃ z, Clear c S (n+m) v z X F := by
  obtain ⟨z,q⟩ := g (T.erase w ∪ X) (P ∪ F)
    ((card_union_le ..).trans ((Nat.add_le_add_right (card_erase_le ..) _).trans tn))
    ((card_union_le ..).trans pn) (by simp [disjoint_left.mp tx p.ends.2])
  exact ⟨z,Clear.join p q tx pf⟩

lemma cutFirst (p : Clear c S 2 v w X F) : ∃ y, Clear c S 1 v y X F := by
  obtain ⟨T,P,p,u,f⟩ := p
  cases p with
  | @step _ v y x w R Q hv blade tail _ _ _ =>
    have yy : y ∉ X := by
      exact disjoint_left.mp u (mem_insert_of_mem (mem_insert_of_mem tail.ends.1))
    have xx : x ∉ X := disjoint_left.mp u (mem_insert_of_mem (mem_insert_self ..))
    exact ⟨y,Long.clearOne hv blade (disjoint_left.mp u (mem_insert_self ..)) yy xx
      (by simpa [Long.ink,Nested.Avoid] using (disjoint_union_left.mp f).1)⟩

lemma delay (hi : i < r) (room : L+6*r ≤ h) (a : Able c S h w i)
    (u : X.card ≤ h-6*(i+1)) (f : F.card ≤ h-6*(i+1))
    (len : n=1 ∨ n=2) (p : Clear c S n v w X F) :
    ∃ y, Clear c S (i+1) v y X F := by
  by_cases l : i+1 ≤ n
  · rcases len with rfl|rfl
    · rw [show i=0 by omega];exact ⟨w,p⟩
    by_cases z : i=0
    · subst i;exact cutFirst p
    rw [show i=1 by omega];exact ⟨w,p⟩
  obtain ⟨T,P,g,t,e⟩ := p
  have bnd := g.count
  rw [show i+1=n+(i+1-n) by omega]
  exact continueAt g (a (i+1-n) (by omega) (by omega)) (by omega) (by omega) t e

theorem makeBoard (pr : 1 ≤ r) (room : L+6*r ≤ h) (no : ∀ v, ¬Supply c S v r L) :
    Nonempty (Board c S r L h) := by
  classical
  have each (v : V) : ∃ i < r, Able c S h v i ∧ ¬ Supply c S v (i+1) (h-6*(i+1)) := by
    have ex : ∃ n, ¬ Supply c S v (n+1) (h-6*(n+1)) := by
      refine ⟨r-1,?_⟩
      rw [Nat.sub_add_cancel pr]
      exact fun e => no v (fun X F x f => e X F (by omega) (by omega))
    have l : Nat.find ex ≤ r-1 := by
      apply Nat.find_min'
      rw [Nat.sub_add_cancel pr]
      exact fun e => no v (fun X F x f => e X F (by omega) (by omega))
    refine ⟨Nat.find ex,by omega,?_,Nat.find_spec ex⟩
    rintro (_|j) a b
    · omega
    exact of_not_not (Nat.find_min ex (m:=j) (by omega))
  choose rank lt ok fail using each
  unfold Supply at fail
  push_neg at fail
  choose U f u b out stop using fail
  refine ⟨⟨rank,U,f,lt,fun x => ⟨(u x).trans (Nat.sub_le ..),(b x).trans (Nat.sub_le ..)⟩,
    out,?_,?_,?_⟩⟩
  · intro x a
    by_contra! e
    obtain ⟨y,p⟩ := a (U x) (f x) ((u x).trans (Nat.sub_le ..))
      ((b x).trans (Nat.sub_le ..)) (out x)
    exact stop x y (by rwa [show rank x=0 by omega])
  · intro x pos X F px pf
    have := lt x
    exact ok x _ pos le_rfl X F (by omega) (by omega)
  intro x y le l len p
  obtain ⟨z,g⟩ := delay (lt x) room (fun j hj e => ok y j hj (e.trans le)) (u x) (b x) len p
  exact stop x z g

lemma Board.lists (o : Board c S r L h) :
    ∃ f, (∀ v, (f v : Finset C).card ≤ 2*h) ∧ Gate c S o.rank f := by
  refine ⟨fun v => o.f v ∪ (o.U v).image (c v),fun v => (card_union_le ..).trans
    ((Nat.add_le_add (o.sz v).2 (card_image_le.trans (o.sz v).1)).trans (by omega)),?_⟩
  intro u hu v _ x _ le b
  by_contra! k
  exact o.block u v le 1 (.inl rfl) (Long.clearOne hu b (o.out u)
    (fun m => k.1 (mem_union_right _ (mem_image_of_mem _ m)))
    (fun m => k.2.1 (mem_union_right _ (mem_image_of_mem _ m)))
    ⟨fun m => k.1 (mem_union_left _ m),fun m => k.2.1 (mem_union_left _ m),
      fun m => k.2.2 (mem_union_left _ m)⟩)

end Rainbow.Ranks
