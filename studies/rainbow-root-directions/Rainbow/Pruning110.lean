import Rainbow.Directions110
import Rainbow.Reservoir
open Finset
namespace Rainbow.Directions
open Packing Long
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S X Y : Finset V} {B F : Finset C} {c : V → V → C}
  {x z : V} {q a b A t m d : ℕ}

def Hop (c : V → V → C) (S : Finset V) (F : Finset C) (x : V) (q : ℕ) (P : V → Prop) :=
  ∀ U : Finset V, ∀ G : Finset C, U.card ≤ q → G.card ≤ q →
    ∃ z ∈ S, ∃ y ∈ S, x ≠ z ∧ z ≠ y ∧ x ≠ y ∧ z ∉ U ∧ y ∉ U ∧
      c x z ∉ F ∪ G ∧ c z y ∉ F ∪ G ∧ c x z ≠ c z y ∧ P y

noncomputable def Tower (c : V → V → C) (S : Finset V) (F : Finset C) (q : ℕ) : ℕ → V → Prop :=
  Nat.rec (motive:=fun _ => V → Prop) (fun v => v ∈ S)
    (fun i prev v => v ∈ S ∧ Fresh c S F v (i+1) q ∧ (1 ≤ i → Hop c S F v q prev))

lemma towerStep : Tower c S F q (d+1) x =
    (x ∈ S ∧ Fresh c S F x (d+1) q ∧ (1 ≤ d → Hop c S F x q (Tower c S F q d))) := rfl

noncomputable def pool (c : V → V → C) (S : Finset V) (F : Finset C) (q d : ℕ) := by
  classical
  exact S.filter (Tower c S F q d)

lemma member : x ∈ pool c S F q d ↔ x ∈ S ∧ Tower c S F q d x := by
  classical
  exact mem_filter

lemma subroots (pd : 1 ≤ d) : pool c S F q d ⊆ roots c S F d q := by
  cases d with
  | zero => omega
  | succ d =>
    intro v hv
    obtain ⟨s,h⟩ := member.mp hv
    rw [towerStep] at h
    exact mem_roots.mpr ⟨s,h.2.1⟩

lemma hopOf (ys : Y ⊆ S) (wide : 2*a+q+1 < Y.card)
    {P : V → Prop} (ready : ∀ v ∈ Y, P v)
    (ok : Reach c S Y x a q) : Hop c S ∅ x q P := by
  intro U G u f
  let Z := Y \ insert x U
  have big : 2*a < Z.card := by
    have := card_insert_le x U
    have h := card_sdiff_add_card_inter Y (insert x U)
    have l := card_le_card (show Y ∩ insert x U ⊆ insert x U from inter_subset_right)
    unfold Z;omega
  obtain ⟨z,hz,y,hy,k,l,o,i,j,e⟩ := ok Z sdiff_subset big (by simp [Z]) U G u f
  obtain ⟨m,b⟩ := mem_sdiff.mp hy
  simp only [mem_insert,not_or] at b
  exact ⟨z,hz,y,ys m,k,l,Ne.symm b.1,o,b.2,by simpa,by simpa,e,ready y m⟩

def Exit (c : V → V → C) (X : Finset V) (q : ℕ) (x : V) :=
  ∀ U : Finset V, ∀ G : Finset C, U.card ≤ q → G.card ≤ q →
    ∃ y ∈ X, x ≠ y ∧ y ∉ U ∧ c x y ∉ G

noncomputable def toll (b q : ℕ) := 1+2*(q+1)+2*(q+1)*b

theorem peel (cap : Caps c S B b A) (xs : X ⊆ S) (q : ℕ) :
    ∃ Y ⊆ X, X.card ≤ Y.card + toll b q ∧ ∀ x ∈ Y, Exit c X (q+1) x := by
  classical
  let Y := X.filter (Exit c X (q+1))
  have fail (x) : ∃ U : Finset V, ∃ G : Finset C, U.card ≤ q+1 ∧ G.card ≤ q+1 ∧
      (x ∈ X \ Y → ∀ y ∈ X, x ≠ y → y ∉ U → c x y ∈ G) := by
    by_cases l : x ∈ X \ Y
    · obtain ⟨h,out⟩ := mem_sdiff.mp l
      have no : ¬Exit c X (q+1) x := fun p => out (mem_filter.mpr ⟨h,p⟩)
      unfold Exit at no
      push_neg at no
      obtain ⟨U,G,u,g,k⟩ := no
      exact ⟨U,G,u,g,fun _ => k⟩
    exact ⟨∅,∅,by simp [l]⟩
  choose U G u g hit using fail
  have ys : Y ⊆ X := filter_subset ..
  have w : (X \ Y).card ≤ toll b q :=
    sparse_lists cap (sdiff_subset.trans xs) G U (fun _ _ => g _) (fun _ _ => u _)
      (fun _ h _ l ne o _ => hit _ h _ (mem_sdiff.mp l).1 ne o)
  rw [card_sdiff ys] at w
  exact ⟨Y,ys,by omega,fun _ h => (mem_filter.mp h).2⟩

lemma shortFresh (h : Fresh c S F x (d+1) q) : Fresh c S F x d q := by
  intro U G u f o
  obtain ⟨_,_,_,r,g,p⟩ := h U G u f o
  obtain ⟨_,_,_,w,i,j⟩ := truncate r (Nat.le_succ _)
  exact ⟨_,_,_,w,g.mono_left i,p.mono_left j⟩

/-- An alternative to the small-colour degree estimate. Two prunings
per level suffice whenever the long-arm pool itself is large. -/
theorem prune (cap : Caps c S B b A) (xs : X ⊆ S)
    (available : ∀ x ∈ X, Fresh c S ∅ x d q) :
    ∃ Y ⊆ X, X.card ≤ Y.card + 2*d*toll b q ∧ ∀ x ∈ Y, Tower c S ∅ q d x := by
  induction d with
  | zero => exact ⟨X,Subset.rfl,by simp,fun _ h => xs h⟩
  | succ d ih =>
    obtain ⟨T,tx,size,ready⟩ := ih (fun _ h => shortFresh (available _ h))
    obtain ⟨Z,zt,num,fromZ⟩ := peel cap (tx.trans xs) q
    obtain ⟨W,wz,len,fromW⟩ := peel cap (zt.trans (tx.trans xs)) q
    have wx := wz.trans (zt.trans tx)
    refine ⟨W,wx,by rw [Nat.mul_succ,add_mul];omega,?_⟩
    intro x h
    rw [towerStep]
    refine ⟨xs (wx h),available x (wx h),fun _ U G u g => ?_⟩
    obtain ⟨z,hz,xz,o,a⟩ := fromW x h U G (by omega) (by omega)
    obtain ⟨y,hy,zy,p,j⟩ := fromZ z hz (insert x U) (insert (c x z) G)
      ((card_insert_le ..).trans (by omega)) ((card_insert_le ..).trans (by omega))
    simp only [mem_insert,not_or] at p j
    exact ⟨z,xs (tx (zt hz)),y,xs (tx hy),xz,zy,Ne.symm p.1,o,p.2,by simpa,
      by simpa using j.2,Ne.symm j.1,ready _ hy⟩

lemma unmerge {j : C} (h : Tower (mask c F j) S ∅ (q+1) d x) :
    Tower c S F q d x := by
  induction d generalizing x with
  | zero => exact h
  | succ d ih =>
    rw [towerStep] at h ⊢
    refine ⟨h.1,(unmask (ordinary.mp h.2.1)).2,?_⟩
    intro pd U G u f
    obtain ⟨z,hz,y,hy,k,l,p,o,r,a,b,e,t⟩ := h.2.2 pd U (insert j G) (by omega)
      ((card_insert_le ..).trans (by omega))
    have clear (v w) (g : mask c F j v w ∉ ∅ ∪ insert j G) :
        c v w ∉ F ∪ G ∧ mask c F j v w = c v w := by
      by_cases i : c v w ∈ F
      · exact (g (by simp [mask,i])).elim
      simp [mask,i] at g ⊢
      exact g.2
    obtain ⟨m,s⟩ := clear _ _ a
    obtain ⟨n,w⟩ := clear _ _ b
    exact ⟨z,hz,y,hy,k,l,p,o,r,m,n,by rwa [s,w] at e,ih t⟩

lemma relax {D : Finset C} (sub : D ⊆ F) (h : Tower c S F q d x) : Tower c S D q d x := by
  induction d generalizing x with
  | zero => exact h
  | succ d ih =>
    rw [towerStep] at h ⊢
    refine ⟨h.1,?_,?_⟩
    · intro U G u f o
      obtain ⟨w,T,P,g,s,a⟩ := h.2.1 U G u f o
      exact ⟨w,T,P,g,s,a.mono_right (union_subset_union sub Subset.rfl)⟩
    intro pd U G u f
    obtain ⟨z,hz,y,hy,k,l,p,o,r,a,b,e,t⟩ := h.2.2 pd U G u f
    have le := union_subset_union sub (Subset.refl G)
    exact ⟨z,hz,y,hy,k,l,p,o,r,fun i => a (le i),fun i => b (le i),e,ih t⟩

end Rainbow.Directions
