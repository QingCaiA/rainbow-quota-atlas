import Rainbow.Gap111

/-! A finite fixed-point computation of the two directed tests. -/
open Finset
namespace Rainbow.ArmClosure
open PruneRank
variable {W : Type*} {X : Finset W} {G : W → W → Prop}
    {p x y : W} {m n d : ℕ}

noncomputable def stage (X : Finset W) (G : W → W → Prop) :
    ℕ → W → W → ℕ → Prop :=
  Nat.rec (motive := fun _ => W → W → ℕ → Prop) (fun _ _ _ => False)
    (fun _ P u v t => P u v t ∨ Hub X G v ∧ (t=0 ∨
      ∃ w ∈ X, u ≠ w ∧ ((G v w ∧ P v w t) ∨
        (0 < t ∧ (∃ z, Triangle X G v w z) ∧ P v w (t-1)))))

lemma update : stage X G (m+1) p x n ↔ stage X G m p x n ∨ Hub X G x ∧ (n=0 ∨
    ∃ y ∈ X, p ≠ y ∧ ((G x y ∧ stage X G m x y n) ∨
      (0 < n ∧ (∃ z, Triangle X G x y z) ∧ stage X G m x y (n-1)))) := Iff.rfl

lemma waitMore {k : ℕ} (le : m ≤ k) (h : stage X G m p x n) : stage X G k p x n := by
  induction le with
  | refl => exact h
  | step _ ih => exact update.mpr (.inl ih)

lemma sound (h : stage X G m p x n) : Ray X G p x n := by
  induction m generalizing p x n with
  | zero => exact False.elim h
  | succ m ih =>
    rcases update.mp h with old|⟨hub,rfl|⟨y,_,ne,⟨e,s⟩|⟨pos,⟨z,t⟩,s⟩⟩⟩
    · exact ih old
    · exact .stop hub
    · exact .pass hub ne e (ih s)
    have r := Ray.climb hub ne t (ih s)
    rwa [Nat.sub_add_cancel pos] at r

noncomputable def steps (X : Finset W) (d : ℕ) := X.card*(X.card*(d+1))

noncomputable def states (X : Finset W) (G : W → W → Prop) (d m : ℕ) : Finset (W × W × ℕ) := by
  classical
  exact (X ×ˢ (X ×ˢ range (d+1))).filter (fun s => stage X G m s.1 s.2.1 s.2.2)

lemma table : (p,x,n) ∈ states X G d m ↔ p ∈ X ∧ x ∈ X ∧ n ≤ d ∧ stage X G m p x n := by
  classical
  simp [states,and_assoc,Nat.lt_succ_iff]

lemma stable (X : Finset W) (G : W → W → Prop) (d : ℕ) :
    ∃ m ≤ steps X d, states X G d (m+1) ⊆ states X G d m := by
  classical
  by_contra! no
  have all (m : ℕ) (small : m ≤ steps X d + 1) : m ≤ (states X G d m).card := by
    induction m with
    | zero => exact Nat.zero_le _
    | succ m ih =>
      have sub : states X G d m ⊆ states X G d (m+1) := by
        rintro ⟨u,v,t⟩ h
        obtain ⟨a,b,l,k⟩ := table.mp h
        exact table.mpr ⟨a,b,l,update.mpr (.inl k)⟩
      exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt
        (card_lt_card (show states X G d m ⊂ states X G d (m+1) from ⟨sub,no m (by omega)⟩)))
  have b := all _ le_rfl
  have c : (states X G d (steps X d+1)).card ≤ steps X d := by
    unfold states steps
    apply le_trans (card_filter_le ..)
    simp only [card_product,card_range,le_refl]
  omega

theorem finiteRay (hp : p ∈ X) (nle : n ≤ d) :
    Ray X G p x n ↔ stage X G (steps X d) p x n := by
  refine ⟨?_,sound⟩
  intro ray
  obtain ⟨m,le,done⟩ := stable X G d
  apply waitMore le
  have add (u v t) (a : u ∈ X) (b : Hub X G v) (lt : t ≤ d)
      (h : stage X G (m+1) u v t) : stage X G m u v t :=
    (table.mp (done (table.mpr ⟨a,b.1,lt,h⟩))).2.2.2
  induction ray with
  | stop h => exact add _ _ _ hp h nle (update.mpr (.inr ⟨h,.inl rfl⟩))
  | pass h ne e tail ih =>
    exact add _ _ _ hp h nle (update.mpr
      (.inr ⟨h,.inr ⟨_,tail.hub.1,ne,.inl ⟨e,ih h.1 nle⟩⟩⟩))
  | climb h ne tri tail ih =>
    exact add _ _ _ hp h nle (update.mpr
      (.inr ⟨h,.inr ⟨_,tail.hub.1,ne,.inr ⟨by omega,⟨_,tri⟩,ih h.1 (by omega)⟩⟩⟩))

def Scanned (X : Finset W) (G : W → W → Prop) (d : ℕ) (u v : W) :=
  G u v ∧ G v u ∧ (v,u,d) ∈ states X G d (steps X d) ∧ (u,v,d) ∈ states X G d (steps X d)

theorem exactScan : Guard X G d p x ↔ Scanned X G d p x := by
  constructor
  · rintro ⟨a,b,h,k⟩
    exact ⟨a,b,table.mpr ⟨k.hub.1,h.hub.1,le_rfl,(finiteRay k.hub.1 le_rfl).mp h⟩,
      table.mpr ⟨h.hub.1,k.hub.1,le_rfl,(finiteRay h.hub.1 le_rfl).mp k⟩⟩
  rintro ⟨a,b,h,k⟩
  exact ⟨a,b,sound (table.mp h).2.2.2,sound (table.mp k).2.2.2⟩

end Rainbow.ArmClosure
