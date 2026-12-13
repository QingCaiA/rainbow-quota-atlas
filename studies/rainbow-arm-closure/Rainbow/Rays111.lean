import Rainbow.Barrier106

/-!
A directed, non-backtracking walk on hubs. A step costs one unit if
certified by a triangle. Ordinary steps propagate the order for free.
The two directions need not have disjoint witnesses.
-/
open Finset
namespace Rainbow.ArmClosure
open PruneRank
variable {W C : Type*} {X : Finset W} {G : W → W → Prop}
  {u v z : W} {r d t n : ℕ}

/-- p is the preceding vertex and x the present vertex. -/
inductive Ray (X : Finset W) (G : W → W → Prop) : W → W → ℕ → Prop
  | stop {p x} : Hub X G x → Ray X G p x 0
  | pass {p x y n} : Hub X G x → p ≠ y → G x y →
      Ray X G x y n → Ray X G p x n
  | climb {p x y z n} : Hub X G x → p ≠ y → Triangle X G x y z →
      Ray X G x y n → Ray X G p x (n+1)

lemma Ray.hub (h : Ray X G u v n) : Hub X G v := by
  cases h <;> assumption

def Guard (X : Finset W) (G : W → W → Prop) (d : ℕ) (u v : W) :=
  G u v ∧ G v u ∧ Ray X G v u d ∧ Ray X G u v d

def Obstruction (X : Finset W) (G : W → W → Prop) (d : ℕ) (square : Prop) :=
  ∃ u v x y, Guard X G d u v ∧ Guard X G d x y ∧
    (square ∨ ∃ z, Triangle X G u v z) ∧ (square ∨ ∃ z, Triangle X G x y z) ∧
    ¬ ((u=x ∧ v=y) ∨ (u=y ∧ v=x))

/-- Only the properties visible on a hypothetical rainbow copy. -/
structure Scene (X : Finset W) (G : W → W → Prop) (r d : ℕ) (square : Prop) (C : Type*) where
  a : W → ℕ
  w : ℕ → ℕ
  j : C
  q : W → C
  ink : W → W → C
  unique : ∀ u ∈ X, ∀ v ∈ X, G u v → ∀ x ∈ X, ∀ y ∈ X, G x y →
    ink u v = ink x y → (u=x ∧ v=y) ∨ (u=y ∧ v=x)
  mono : Monotone w
  bound : ∀ x, Hub X G x → a x < w (r+2+d)
  down : ∀ x y, Hub X G x → Hub X G y → G x y →
    w (r+2) ≤ a x → a y ≤ a x → ink x y = q x
  next : ∀ x y z, Hub X G x → Hub X G y → Triangle X G x y z →
    ∀ t, r+2 ≤ t → w t ≤ a x → a y < w (t+1) → ink x y = q x
  lock : ∀ x y, Hub X G x → Hub X G y → G x y →
    (square ∨ ∃ z, Triangle X G x y z) →
    a x < w (r+2) → a y < w (r+2) → ink x y = j

variable {square : Prop} (s : Scene X G r d square C)

lemma Scene.split (a : Hub X G v) (b : Hub X G u) (f : Hub X G z)
    (ne : u ≠ z) (ab : G v u) (af : G v z) : s.ink v u ≠ s.ink v z := by
  intro e
  exact ne ((s.unique _ a.1 _ b.1 ab _ a.1 _ f.1 af e).elim
    (fun h => h.2) (fun h => h.2.trans h.1))

theorem climbBound (sym : ∀ x y, G x y → G y x) (h : Ray X G u v n) (prev : Hub X G u) (edge : G v u)
    (old : s.a u ≤ s.a v) (lo : r+2 ≤ t) (room : r+2+d ≤ t+n) :
    s.a v < s.w t := by
  induction h generalizing t with
  | stop x => exact (s.bound _ x).trans_le (s.mono (by omega))
  | @pass p x y n hx ne e rest ih =>
    by_contra! high
    have large := (s.mono lo).trans high
    have clash := s.split hx prev rest.hub ne edge e
    have back := s.down _ _ hx prev edge large old
    rcases le_total (s.a y) (s.a x) with le|le
    · exact clash (back.trans (s.down _ _ hx rest.hub e large le).symm)
    exact not_lt_of_ge (high.trans le) (ih hx (sym _ _ e) le lo room)
  | @climb p x y z n hx ne tri rest ih =>
    by_contra! high
    have large := (s.mono lo).trans high
    have e := tri.2.2.2.1
    have clash := s.split hx prev rest.hub ne edge e
    have back := s.down _ _ hx prev edge large old
    rcases le_total (s.a y) (s.a x) with le|le
    · exact clash (back.trans (s.down _ _ hx rest.hub e large le).symm)
    have small := ih hx (sym _ _ e) le (show r+2 ≤ t+1 by omega) (by omega)
    exact clash (back.trans (s.next _ _ _ hx rest.hub tri _ lo high small).symm)

theorem forced (sym : ∀ x y, G x y → G y x) (g : Guard X G d u v)
    (ok : square ∨ ∃ z, Triangle X G u v z) : s.ink u v = s.j := by
  obtain ⟨e,f,left,right⟩ := g
  have hu := left.hub
  have hv := right.hub
  apply s.lock _ _ hu hv e ok
  · rcases le_total (s.a v) (s.a u) with a|a
    · exact climbBound s sym left hv e a le_rfl le_rfl
    exact a.trans_lt (climbBound s sym right hu f a le_rfl le_rfl)
  rcases le_total (s.a u) (s.a v) with a|a
  · exact climbBound s sym right hu f a le_rfl le_rfl
  exact a.trans_lt (climbBound s sym left hv e a le_rfl le_rfl)

theorem collision (sym : ∀ x y, G x y → G y x) (bad : Obstruction X G d square)
    (scene : Scene X G r d square C) : False := by
  obtain ⟨_,_,_,_,f,g,h,k,ne⟩ := bad
  exact ne (scene.unique _ f.2.2.1.hub.1 _ f.2.2.2.hub.1 f.1
    _ g.2.2.1.hub.1 _ g.2.2.2.hub.1 g.1 ((forced scene sym f h).trans (forced scene sym g k).symm))

end Rainbow.ArmClosure
