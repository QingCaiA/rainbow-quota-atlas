import Rainbow.Joints


open Finset
namespace Rainbow.Long
open Nested
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T X Y Z : Finset V} {B D F : Finset C} {c : V → V → C}
  {v w y z x : V} {b A d q a t : ℕ}

variable {a' u : V} {m n : ℕ} {P Q : Finset C}

noncomputable def ink (c : V → V → C) (u v x : V) : Finset C := {c u v,c u x,c v x}

inductive Run (c : V → V → C) (S : Finset V) : ℕ → V → V → Finset V → Finset C → Prop
  | nil {u} : u ∈ S → Run c S 0 u u {u} ∅
  | step {n u v x w T P} : u ∈ S → Blade c S u (v,x) → Run c S n v w T P →
      u ∉ T → x ∉ T → Disjoint (ink c u v x) P →
      Run c S (n+1) u w (insert u (insert x T)) (ink c u v x ∪ P)

lemma Run.ends (p : Run c S n v w T P) : v ∈ T ∧ w ∈ T := by
  induction p with
  | nil => simp
  | step _ _ _ _ _ _ ih => exact ⟨mem_insert_self ..,mem_insert_of_mem (mem_insert_of_mem ih.2)⟩

lemma Run.count (p : Run c S n v w T P) : T.card ≤ 2*n+1 ∧ P.card ≤ 3*n := by
  induction p with
  | nil => simp
  | @step m u v x w T P _ _ _ _ _ _ ih =>
    have a := card_insert_le x T
    have b := card_insert_le u (insert x T)
    have d : (ink c u v x).card ≤ 3 := ChainRate.three_colours ..
    have e := card_union_le (ink c u v x) P
    constructor <;> omega

lemma single (hu : v ∈ S) (h : Blade c S v (w,x)) :
    Run c S 1 v w (insert v (insert x {w})) (ink c v w x) := by
  simpa only [union_empty] using Run.step hu h (Run.nil h.left)
    (by simpa using h.vl) (by simpa using h.lr.symm) (disjoint_empty_right _)

lemma Run.join (p : Run c S m u v T P) (q : Run c S n v w Y Q)
    (apart : ∀ a ∈ T, a ∈ Y → a = v) (diff : Disjoint P Q) :
    Run c S (m+n) u w (T ∪ Y) (P ∪ Q) := by
  induction p with
  | @nil v hv =>
    rw [zero_add,empty_union,union_eq_right.mpr (singleton_subset_iff.mpr q.ends.1)]
    exact q
  | @step m u v x z T P h b p ut xt dis ih =>
    have small : ∀ a ∈ T, a ∈ Y → a=z :=
      fun a ha => apart a (mem_insert_of_mem (mem_insert_of_mem ha))
    have d := disjoint_union_left.mp diff
    rw [Nat.succ_add,insert_union,insert_union,union_assoc]
    apply Run.step h b (ih q small d.2)
    · exact fun a => (mem_union.mp a).elim ut fun e =>
        ut ((apart u (mem_insert_self ..) e).symm ▸ p.ends.2)
    · exact fun a => (mem_union.mp a).elim xt fun e =>
        xt ((apart x (mem_insert_of_mem (mem_insert_self ..)) e).symm ▸ p.ends.2)
    exact disjoint_union_right.mpr ⟨dis,d.1⟩

lemma Run.reverse (sc : ∀ u v, c u v = c v u) (p : Run c S n v w T P) :
    Run c S n w v T P := by
  induction p with
  | nil h => exact .nil h
  | @step m u v x z T P h b p ut xt dis ih =>
    have g : Blade c S v (u,x) :=
      ⟨h,b.right,b.vl.symm,b.lr,b.vr,by change c v u ≠ c v x;rw [sc];exact b.first,
        by change c v u ≠ c u x;rw [sc];exact b.spokes,b.second.symm⟩
    have d : ink c v u x = ink c u v x := by
      ext i
      simp [ink,sc v u,or_comm]
    have t := single b.left g
    rw [d] at t
    have z1 := ih.join t (by
      intro a ha m
      simp only [mem_insert,mem_singleton] at m
      rcases m with rfl|rfl|rfl
      · rfl
      · exact (xt ha).elim
      exact (ut ha).elim) dis.symm
    rw [union_comm P,show T ∪ insert v (insert x {u}) = insert u (insert x T) by
      ext a
      simp only [mem_union,mem_insert,mem_singleton]
      have : a=v → a ∈ T := fun e => e.symm ▸ p.ends.1
      tauto] at z1
    exact z1

def Clear (c : V → V → C) (S : Finset V) (n : ℕ) (v w : V) (U : Finset V) (F : Finset C) :=
  ∃ T P, Run c S n v w T P ∧ Disjoint T U ∧ Disjoint P F

lemma Clear.reverse (sc : ∀ u v, c u v = c v u) (p : Clear c S n v w X F) :
    Clear c S n w v X F := by
  obtain ⟨T,P,g,a,b⟩ := p
  exact ⟨T,P,g.reverse sc,a,b⟩

lemma Clear.join (p : Run c S m u v T P)
    (q : Clear c S n v w (T.erase v ∪ X) (P ∪ F))
    (a : Disjoint T X) (b : Disjoint P F) : Clear c S (m+n) u w X F := by
  obtain ⟨Y,Q,g,e,f⟩ := q
  obtain ⟨l,k⟩ := disjoint_union_right.mp e
  obtain ⟨s,r⟩ := disjoint_union_right.mp f
  exact ⟨_,_,p.join g (fun z hz zy => by
    by_contra ne;exact disjoint_left.mp l zy (mem_erase.mpr ⟨ne,hz⟩)) s.symm,
    disjoint_union_left.mpr ⟨a,k⟩,disjoint_union_left.mpr ⟨b,r⟩⟩

lemma clearOne (hv : v ∈ S) (h : Blade c S v (w,x)) (v0 : v ∉ X)
    (w0 : w ∉ X) (x0 : x ∉ X) (av : Avoid c v w x F) : Clear c S 1 v w X F :=
  ⟨_,_,single hv h,by simp [v0,w0,x0],by simpa [ink,Avoid] using av⟩

def Supply (c : V → V → C) (S : Finset V) (v : V) (n h : ℕ) :=
  ∀ U : Finset V, ∀ F : Finset C, U.card ≤ h → F.card ≤ h → v ∉ U →
    ∃ w, Clear c S n v w U F

def Port (c : V → V → C) (S : Finset V) (v w : V) (i : C) :=
  v ≠ w ∧ ∀ U : Finset V, ∀ F : Finset C, U.card ≤ 50 → F.card ≤ 50 →
    v ∉ U → w ∉ U → i ∉ F → ∃ n, (n=1 ∨ n=2) ∧ Clear c S n v w U F

lemma Port.reverse {i : C} (sc : ∀ u v, c u v = c v u) (p : Port c S v w i) :
    Port c S w v i := by
  refine ⟨p.1.symm,fun U F a b h g e => ?_⟩
  obtain ⟨n,l,d⟩ := p.2 U F a b g h e
  exact ⟨n,l,d.reverse sc⟩

end Rainbow.Long

