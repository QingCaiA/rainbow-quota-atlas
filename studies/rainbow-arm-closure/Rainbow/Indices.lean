import Rainbow.Border

open Finset
namespace Rainbow.Cascade
open Nested Long
variable {V C : Type*} [DecidableEq V] {k u v s t x : ℕ} {S : Finset V}
  {w : ℕ → ℕ} {a : V → ℕ} {j : C} {q : V → C}

noncomputable def front (S : Finset V) (a : V → ℕ) (t : ℕ) := S.filter fun y => a y < t

omit [DecidableEq V] in
lemma front_le {l : ℕ} (lt : l ≤ t) : front S a l ⊆ front S a t :=
  fun _ e => mem_filter.mpr ⟨(mem_filter.mp e).1,(mem_filter.mp e).2.trans_le lt⟩

lemma indexSet (S : Finset V) : ∃ a : V → ℕ, (∀ y ∈ S, a y < S.card) ∧
    ∀ t ≤ S.card, (front S a t).card = t := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => 0,by simp,fun t h => by simp [front] at *;omega⟩
  | @insert y T hy ih =>
    obtain ⟨a,small,count⟩ := ih
    let b := fun z => if z=y then T.card else a z
    rw [card_insert_of_not_mem hy]
    have h (z) (hz : z ∈ T) : b z = a z := if_neg (show z ≠ y from fun e => hy (e ▸ hz))
    have all (z) (hz : z ∈ insert y T) : b z < T.card+1 := by
      rcases mem_insert.mp hz with rfl|m
      · simp [b]
      rw [h z m]
      exact Nat.lt_succ_of_lt (small z m)
    refine ⟨b,all,?_⟩
    intro t ht
    by_cases e : t = T.card+1
    · subst t
      rw [front,filter_true_of_mem all,card_insert_of_not_mem hy]
    have eq : front (insert y T) b t = front T a t := by
      ext z
      by_cases zy : z=y
      · subst z
        simp [front,b,hy,show ¬ T.card < t by omega]
      simp [front,b,zy]
    rw [eq,count t (by omega)]

/-- A colour restriction is imposed only across a permitted cut, or
    between two vertices of the innermost block. -/
def Across (w : ℕ → ℕ) (v : ℕ) (a : V → ℕ) (j : C) (q : V → C) (y z : V) (i : C) :=
  ∃ l, a y < w l ∧ w l ≤ a z ∧ i = if a z < v then j else q z

def Live (w : ℕ → ℕ) (v : ℕ) (a : V → ℕ) (j : C) (q : V → C) (y z : V) (i : C) :=
  (a y < v ∧ a z < v ∧ i=j) ∨ Across w v a j q y z i ∨ Across w v a j q z y i

omit [DecidableEq V] in
lemma Live.flip {y z : V} {i : C} (h : Live w v a j q y z i) : Live w v a j q z y i := by
  rcases h with ⟨p,r,e⟩|h|h
  · exact .inl ⟨r,p,e⟩
  · exact .inr (.inr h)
  exact .inr (.inl h)

def Centre (S : Finset V) (u v s : ℕ) (j : Fin k) (f : Cuts.Money k) :=
  ∃ (c : V → V → Fin k) (a : V → ℕ) (q : V → Fin k),
    (∀ x y, c x y = c y x) ∧
    (∀ l, mass c S {l} = 2*(f l + if l=j then toll v s else 0)) ∧
    (∀ y ∈ S, a y < u) ∧
    (∀ t ≤ u, t ≤ s ∨ v ≤ t → (front S a t).card = t) ∧
    (∀ y ∈ S, ∀ z ∈ S, ∀ b, Blade c S y (z,b) → a y < v ∧ a z < v ∧ c y z = j) ∧
    ∀ y ∈ S, ∀ z ∈ S, a y < a z → (a y < s ∨ v ≤ a z) →
      c y z = if a z < v then j else q z

lemma baseSize {f : Cuts.Money k} (p : Base v s u f) : v ≤ u := by
  induction p with
  | ground _ => exact le_rfl
  | grow _ _ ih => exact Nat.le_succ_of_le ih

lemma centre (j : Fin k) (sv : s ≤ v) {f : Cuts.Money k} (pl : Base v s u f)
    (S : Finset V) (hu : S.card = u) : Centre S u v s j f := by
  induction pl generalizing S with
  | ground pl =>
    obtain ⟨c,Y,q,sc,m,h,cy,pick⟩ := initial j sv pl S hu
    have e : Y = S := eq_of_subset_of_card_le h.sub (by omega)
    subst Y
    obtain ⟨D,ds,l,g,_⟩ := pick s sv (.inl le_rfl)
    obtain ⟨a,small,count⟩ := indexSet D
    let b := fun z => if z ∈ D then a z else s
    have lt (z) (hz : z ∈ S) : b z < v := by
      by_cases zd : z ∈ D
      · simp only [b,if_pos zd]
        have := small z zd
        omega
      have ne : v ≠ s := fun eq => zd ((eq_of_subset_of_card_le ds (by omega)).symm ▸ hz)
      simp [b,zd,show s < v by omega]
    refine ⟨c,b,q,sc,m,lt,?_,fun y hy z hz x r => ⟨lt _ hy,lt _ hz,h.hub y hy z hz x r⟩,?_⟩
    · intro t tv ok
      rcases ok with ts|vt
      · have eq : front S b t = front D a t := by
          ext z
          by_cases m : z ∈ D
          · simp [front,b,m,ds m]
          simp [front,b,m,show ¬ s<t by omega]
        rw [eq,count t (by omega)]
      rw [show t=v by omega,front,filter_true_of_mem lt,hu]
    intro y _ z hz _ lo
    have yd : y ∈ D := by
      by_contra out
      have := lt _ hz
      rw [show b y = s by simp [b,out]] at lo
      omega
    rw [if_pos (lt _ hz)]
    exact g le_rfl y yd z hz
  | @grow u f pl i ih =>
    obtain ⟨w,hw⟩ := card_pos.mp (show 0 < S.card by omega)
    let T := S.erase w
    have ht : T.card = u := by have := card_erase_add_one hw;unfold T;omega
    have fresh : w ∉ T := by simp [T]
    obtain ⟨c,a,q,sc,m,lt,count,g,paid⟩ := ih T ht
    have vu := baseSize pl
    have ne {y} (hy : y ∈ T) : y ≠ w := fun e => fresh (e ▸ hy)
    rw [show S = insert w T from (insert_erase hw).symm]
    let l := fun _ : V => i
    let q' := fun y => if y=w then i else q y
    let b := fun y => if y=w then u else a y
    have all (y) (hy : y ∈ insert w T) : b y < u+1 := by
      rcases mem_insert.mp hy with rfl|yt
      · simp [b]
      simp [b,ne yt,Nat.lt_succ_of_lt (lt y yt)]
    refine ⟨Nested.extend c w l,b,q',esym sc w l,?_,all,?_,?_,?_⟩
    · intro z
      have a1 := mass_step c fresh (Subset.refl T) i i z
      rw [m,ht] at a1
      simp only [ite_self,Nat.sub_self,add_zero] at a1
      unfold l
      rw [a1]
      dsimp only
      omega
    · intro t tu ok
      by_cases e : t=u+1
      · rw [e,front,filter_true_of_mem all,card_insert_of_not_mem fresh,ht]
      have eq : front (insert w T) b t = front T a t := by
        ext z
        by_cases zy : z=w
        · subst z
          simp [front,b,fresh,show ¬ u < t by omega]
        simp [front,b,zy]
      rw [eq,count _ (by omega) ok]
    · intro y hy z hz x blade
      rcases mem_insert.mp hy with e|yt
      · subst y
        exact (blade.spokes (by simp [Nested.extend,l])).elim
      rcases mem_insert.mp hz with e|zt
      · subst z
        exact (blade.first (by simp [Nested.extend,l])).elim
      rcases mem_insert.mp blade.right with e|xt
      · change x=w at e
        subst x
        exact (blade.second (by simp [Nested.extend,l])).elim
      simpa [Nested.extend,b,ne yt,ne zt] using g y yt z zt x (keep fresh yt zt xt blade)
    intro y hy z hz ltz ok
    rcases mem_insert.mp hz with rfl|zt
    · rw [esym sc]
      simp [b,q',Nested.extend,l,show ¬ u < v by omega]
    rcases mem_insert.mp hy with rfl|yt
    · have := lt z zt
      simp [b,ne zt] at ltz
      omega
    simp only [b,if_neg (ne yt),if_neg (ne zt)] at ltz ok
    simpa [b,q',Nested.extend,ne yt,ne zt] using paid y yt z zt ltz ok

end Rainbow.Cascade
