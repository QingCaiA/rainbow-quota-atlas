import Rainbow.Run
import Rainbow.Separation

open Finset
namespace Rainbow.Long
open Nested
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T X Y Z : Finset V} {B D F : Finset C} {c : V → V → C}
  {v w y z x : V} {b A d q a t : ℕ}

open ChainRate
variable {m n : ℕ}

def Ordered (m i j : ℕ) := loose m i j ∧ i < j
def Lab (c : V → V → C) (n : ℕ) (v : V) (T : Finset V) (P : Finset C) :=
  ∃ f : ℕ → V, f 0 = v ∧ (∀ i ≤ 2*n, f i ∈ T) ∧ (∀ i ≤ 2*n, ∀ j ≤ 2*n, f i = f j → i=j) ∧
    (∀ i j, Ordered n i j → c (f i) (f j) ∈ P) ∧
    ∀ i j, Ordered n i j → ∀ a b, Ordered n a b → c (f i) (f j) = c (f a) (f b) → i=a ∧ j=b

omit [DecidableEq V] [DecidableEq C] in
lemma front {f : ℕ → V} {i j : ℕ} (h : Ordered (n+1) i j) (u : f 0 = v)
    (l : f 1 = x) (r : f 2 = w) :
    (i=0 ∧ j=1 ∧ c (f i) (f j) = c v x) ∨
    (i=0 ∧ j=2 ∧ c (f i) (f j) = c v w) ∨
    (i=1 ∧ j=2 ∧ c (f i) (f j) = c x w) ∨
    (2 ≤ i ∧ 2 ≤ j ∧ Ordered n (i-2) (j-2)) := by
  obtain ⟨⟨_,k,hk,a,b,d,e⟩,lt⟩ := h
  by_cases s : k=0
  · rcases (show (i=0 ∧ j=1) ∨ (i=0 ∧ j=2) ∨ (i=1 ∧ j=2) by omega) with
      ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [u,l,r]
  exact .inr (.inr (.inr ⟨by omega,by omega,⟨by omega,k-1,by omega,by omega,by omega,
    by omega,by omega⟩,by omega⟩))

set_option maxHeartbeats 2100000 in
lemma label (sc : ∀ u v, c u v = c v u) (p : Run c S n v w T F) : Lab c n v T F := by
  induction p with
  | @nil u h =>
    refine ⟨fun _ => u,rfl,fun _ _ => mem_singleton_self _,by intros;omega,?_,?_⟩
    · rintro i j ⟨⟨_,k,h,_⟩,_⟩;omega
    rintro i j ⟨⟨_,k,h,_⟩,_⟩;omega
  | @step n u v x w T P h b p ut xt dis ih =>
    obtain ⟨f,f0,im,inj,col,rain⟩ := ih
    let g := fun i : ℕ => if i=0 then u else if i=1 then x else f (i-2)
    have g0 : g 0 = u := rfl
    have g1 : g 1 = x := rfl
    have g2 : g 2 = v := f0
    have old (i) (l : 2 ≤ i) : g i = f (i-2) := by simp [g,show i≠0 by omega,show i≠1 by omega]
    have ux : u ≠ x := b.vr
    have back (i) (l : 2 ≤ i) (e : i ≤ 2*(n+1)) : g i ∈ T := by rw [old _ l];exact im _ (by omega)
    have pos (i) (l : i ≤ 2*(n+1)) :
        (i=0 ∧ g i = u) ∨ (i=1 ∧ g i = x) ∨ (2 ≤ i ∧ g i ∈ T) := by
      rcases (show i=0 ∨ i=1 ∨ 2 ≤ i by omega) with rfl|rfl|m
      · exact .inl ⟨rfl,g0⟩
      · exact .inr (.inl ⟨rfl,g1⟩)
      exact .inr (.inr ⟨m,back i m l⟩)
    have cases (i j) (o : Ordered (n+1) i j) :
        (i=0 ∧ j=1 ∧ c (g i) (g j) = c u x) ∨
        (i=0 ∧ j=2 ∧ c (g i) (g j) = c u v) ∨
        (i=1 ∧ j=2 ∧ c (g i) (g j) = c v x) ∨
        (2 ≤ i ∧ 2 ≤ j ∧ Ordered n (i-2) (j-2) ∧ c (g i) (g j) ∈ P) := by
      have t := front (c:=c) o g0 g1 g2
      rw [sc x v] at t
      rcases t with m|m|m|⟨a,d,e⟩
      · exact .inl m
      · exact .inr (.inl m)
      · exact .inr (.inr (.inl m))
      exact .inr (.inr (.inr ⟨a,d,e,by rw [old _ a,old _ d];exact col _ _ e⟩))
    refine ⟨g,g0,?_,?_,?_,?_⟩
    · intro i l
      rcases pos i l with m|m|m <;> simp [m.2]
    · intro i l j d e
      by_cases h : 2 ≤ i ∧ 2 ≤ j
      · rw [old i h.1,old j h.2] at e
        have := inj _ (by omega) _ (by omega) e
        omega
      have a := pos i l
      have b := pos j d
      rcases a with p1|p1|p1 <;> rcases b with p2|p2|p2
      · omega
      · exact (ux (p1.2.symm.trans (e.trans p2.2))).elim
      · exact (ut ((e.symm.trans p1.2) ▸ p2.2)).elim
      · exact (ux (p2.2.symm.trans (e.symm.trans p1.2))).elim
      · omega
      · exact (xt ((e.symm.trans p1.2) ▸ p2.2)).elim
      · exact (ut ((e.trans p2.2) ▸ p1.2)).elim
      · exact (xt ((e.trans p2.2) ▸ p1.2)).elim
      · omega
    · intro i j l
      rcases cases _ _ l with m|m|m|m
      · simp [ink,m.2.2]
      · simp [ink,m.2.2]
      · simp [ink,m.2.2]
      exact mem_union_right _ m.2.2.2
    intro i j l a d t e
    have no1 : c u v ∉ P := disjoint_left.mp dis (by simp [ink])
    have no2 : c u x ∉ P := disjoint_left.mp dis (by simp [ink])
    have no3 : c v x ∉ P := disjoint_left.mp dis (by simp [ink])
    have h1 : c u v ≠ c u x := b.spokes
    have h2 : c u v ≠ c v x := b.first
    have h3 : c u x ≠ c v x := b.second
    have new1 := cases _ _ l
    have new2 := cases _ _ t
    by_cases m : 2 ≤ i ∧ 2 ≤ j ∧ 2 ≤ a ∧ 2 ≤ d
    · rw [old i m.1,old j m.2.1,old a m.2.2.1,old d m.2.2.2] at e
      have o1 : Ordered n (i-2) (j-2) := by rcases new1 with q|q|q|q <;> first | omega | exact q.2.2.1
      have o2 : Ordered n (a-2) (d-2) := by rcases new2 with q|q|q|q <;> first | omega | exact q.2.2.1
      have := rain _ _ o1 _ _ o2 e
      omega
    rcases new1 with l1|l1|l1|l1 <;> rcases new2 with l2|l2|l2|l2
    · omega
    · exact (h1.symm (l1.2.2.symm.trans (e.trans l2.2.2))).elim
    · exact (h3 (l1.2.2.symm.trans (e.trans l2.2.2))).elim
    · exact (no2 ((e.symm.trans l1.2.2) ▸ l2.2.2.2)).elim
    · exact (h1 (l1.2.2.symm.trans (e.trans l2.2.2))).elim
    · omega
    · exact (h2 (l1.2.2.symm.trans (e.trans l2.2.2))).elim
    · exact (no1 ((e.symm.trans l1.2.2) ▸ l2.2.2.2)).elim
    · exact (h3.symm (l1.2.2.symm.trans (e.trans l2.2.2))).elim
    · exact (h2.symm (l1.2.2.symm.trans (e.trans l2.2.2))).elim
    · omega
    · exact (no3 ((e.symm.trans l1.2.2) ▸ l2.2.2.2)).elim
    · exact (no2 ((e.trans l2.2.2) ▸ l1.2.2.2)).elim
    · exact (no1 ((e.trans l2.2.2) ▸ l1.2.2.2)).elim
    · exact (no3 ((e.trans l2.2.2) ▸ l1.2.2.2)).elim
    · omega


theorem copy (sc : ∀ u v, c u v = c v u) (p : Run c S n v w T F) (mn : m ≤ n) :
    Graph.Copy c (range (2*m+1)) (loose m) := by
  obtain ⟨f,_,_,inj,_,rain⟩ := label sc p
  have sort (i j) (e : loose m i j) : Ordered n i j ∨ Ordered n j i := by
    obtain ⟨ne,k,h,a,b,d,g⟩ := e
    rcases lt_or_gt_of_ne ne with l|l
    · exact .inl ⟨⟨ne,k,h.trans_le mn,a,b,d,g⟩,l⟩
    exact .inr ⟨⟨ne.symm,k,h.trans_le mn,d,g,a,b⟩,l⟩
  refine ⟨f,?_,?_⟩
  · intro i a j b e
    have := mem_range.mp a
    have := mem_range.mp b
    exact inj i (by omega) j (by omega) e
  intro i _ j _ a u _ y _ b e
  rcases sort i j a with l|l <;> rcases sort u y b with r|r
  · exact .inl (rain _ _ l _ _ r e)
  · exact .inr (rain _ _ l _ _ r (e.trans (sc ..)))
  · exact .inr (rain _ _ l _ _ r ((sc ..).trans e)).symm
  exact .inl (rain _ _ l _ _ r ((sc ..).trans (e.trans (sc ..)))).symm

end Rainbow.Long
