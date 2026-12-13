import Rainbow.Corridor106


/-! A certificate on the actual target vertices. The previous part of a
path extension contains the two endpoints and none of its interior. -/
open Finset
namespace Rainbow.Crossing

variable {V C : Type*} {S U : Finset V} {c : V → V → C} {B F : Finset C}
    {b A h m l : ℕ} {x y : V} {G : ℕ → ℕ → Prop} {D X : Finset ℕ}
    {p : ℕ → ℕ} {f : ℕ → V}

def OnPath (p : ℕ → ℕ) (l a b : ℕ) :=
  ∃ i < l, (a=p i ∧ b=p (i+1)) ∨ (b=p i ∧ a=p (i+1))

structure Segment (D X : Finset ℕ) (G : ℕ → ℕ → Prop) (p : ℕ → ℕ) (l : ℕ) : Prop where
  long : 3 ≤ l
  simple : Set.InjOn p ↑(range (l+1))
  left : p 0 ∈ D
  right : p l ∈ D
  fresh : ∀ i, 0 < i → i < l → p i ∉ X
  cover : ∀ a ∈ X ∪ verts p l, ∀ b ∈ X ∪ verts p l, G a b →
    (a ∈ X ∧ b ∈ X) ∨ OnPath p l a b

inductive Plan (D : Finset ℕ) (G : ℕ → ℕ → Prop) (m : ℕ) : Finset ℕ → Prop
  | start : Plan D G m D
  | add {X p l} : m ≤ l → Plan D G m X → Segment D X G p l → Plan D G m (X ∪ verts p l)

abbrev Routes (D : Finset ℕ) (G : ℕ → ℕ → Prop) := Plan D G 3

lemma Plan.sub (a : Plan D G m X) : D ⊆ X := by
  induction a with
  | start => exact Subset.rfl
  | add _ _ _ ih => exact ih.trans subset_union_left

lemma Segment.bound (a : Segment D X G p l) (small : (X ∪ verts p l).card ≤ m) :
    l+1 ≤ m := by
  have r := (card_le_card (show verts p l ⊆ X ∪ verts p l from subset_union_right)).trans small
  rwa [verts,card_image_of_injOn a.simple,card_range] at r

def Channel [DecidableEq V] [DecidableEq C] (c : V → V → C) (S : Finset V) (m : ℕ)
    (h : ℕ) (x y : V) :=
  ∀ U : Finset V, ∀ F : Finset C, U.card ≤ h → F.card ≤ h → x ∉ U → y ∉ U →
    ∀ l, m ≤ l → l ≤ h → ∃ g, Trail c (S \ U) F g l ∧ g 0=x ∧ g l=y

abbrev OpenPair [DecidableEq V] [DecidableEq C] (c : V → V → C) (S : Finset V) := Channel c S 3

noncomputable def price (h : ℕ) := freeRate h + h

theorem openings [DecidableEq V] [DecidableEq C]
    (cap : Caps c S B b A) (hh : 3 ≤ h) (xs : x ∈ S) (ys : y ∈ S) (ne : x ≠ y)
    (dx : price h*b < (nbr c S B x).card) (dy : price h*b < (nbr c S B y).card) :
    OpenPair c S h x y := by
  intro U F hu hf xu yu l low hi
  have plenty (v : V) (big : price h*b < (nbr c S B v).card) :
      freeRate h*b < (nbr c (S \ U) B v).card := by
    have sub : nbr c S B v ⊆ nbr c (S \ U) B v ∪ U := by
      intro z hz
      by_cases a : z ∈ U
      · exact mem_union_right _ a
      obtain ⟨m,g⟩ := mem_nbr.mp hz
      exact mem_union_left _ (mem_nbr.mpr ⟨mem_sdiff.mpr ⟨m,a⟩,g⟩)
    have := (card_le_card sub).trans (card_union_le ..)
    have := Nat.le_mul_of_pos_right h cap.pos
    unfold price at big
    rw [add_mul] at big
    omega
  exact free_bridge (cap.sub sdiff_subset Subset.rfl) hh (mem_sdiff.mpr ⟨xs,xu⟩)
    (mem_sdiff.mpr ⟨ys,yu⟩) ne (plenty x dx) (plenty y dy) l low hi F hf

def Maps (c : V → V → C) (S : Finset V) (G : ℕ → ℕ → Prop) (X : Finset ℕ)
    (f : ℕ → V) :=
  (∀ a ∈ X, f a ∈ S) ∧ Set.InjOn f ↑X ∧
    ∀ x ∈ X, ∀ y ∈ X, G x y → ∀ v ∈ X, ∀ w ∈ X, G v w →
      c (f x) (f y) = c (f v) (f w) → (x=v ∧ y=w) ∨ (x=w ∧ y=v)

lemma pathColour {g : ℕ → V} {u : ℕ → V} {a b : ℕ} (sym : ∀ v w, c v w = c w v)
    (eq : ∀ i ≤ l, u (p i) = g i) (over : OnPath p l a b) :
    ∃ i < l, c (u a) (u b) = c (g i) (g (i+1)) ∧
      ((a=p i ∧ b=p (i+1)) ∨ (b=p i ∧ a=p (i+1))) := by
  obtain ⟨i,hi,e⟩ := over
  refine ⟨i,hi,?_,e⟩
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [eq _ hi.le,eq _ hi]
  rw [sym,eq _ hi.le,eq _ hi]

set_option maxHeartbeats 1200000 in
theorem splice [DecidableEq V] [DecidableEq C] {g : ℕ → V}
    (sym : ∀ a b, c a b = c b a) (sub : D ⊆ X) (a : Segment D X G p l)
    (old : Maps c S G X f)
    (t : Trail c (S \ U) F g l) (g0 : g 0 = f (p 0)) (gl : g l = f (p l))
    (ban : ∀ i ∈ X, f i ∉ U → f i = f (p 0) ∨ f i = f (p l))
    (ink : ∀ i ∈ X, ∀ j ∈ X, c (f i) (f j) ∈ F) :
    ∃ u, Maps c S G (X ∪ verts p l) u ∧ ∀ i ∈ X, u i = f i := by
  classical
  let u := fun x => if h : ∃ i ≤ l, p i = x then g h.choose else f x
  have on (i) (hi : i ≤ l) : u (p i) = g i := by
    have e : ∃ j ≤ l, p j = p i := ⟨i,hi,rfl⟩
    rw [show u (p i) = _ from dif_pos e]
    exact congrArg g (a.simple (mem_range.mpr (by have := e.choose_spec.1;omega))
      (mem_range.mpr (by omega)) e.choose_spec.2)
  have keep (i) (hi : i ∈ X) : u i = f i := by
    by_cases e : ∃ j ≤ l, p j = i
    · obtain ⟨j,hj,rfl⟩ := e
      rw [on _ hj]
      by_cases z : j=0
      · rwa [z]
      have := show j=l by by_contra n; exact a.fresh j (by omega) (by omega) hi
      rwa [this]
    exact dif_neg e
  have cross (i) (hi : i ∈ X) (j) (hj : j ≤ l) (e : u i = u (p j)) : i=p j := by
    rw [keep _ hi,on _ hj] at e
    have out := (mem_sdiff.mp (t.sub _ hj)).2
    rw [← e] at out
    rcases ban _ hi out with v|v
    · have z := t.inj (mem_range.mpr (by omega : j < l+1)) (mem_range.mpr (by omega : 0 < l+1))
        (e.symm.trans (v.trans g0.symm))
      rw [z]; exact old.2.1 hi (sub a.left) v
    have z := t.inj (mem_range.mpr (by omega : j < l+1)) (mem_range.mpr (by omega : l < l+1))
      (e.symm.trans (v.trans gl.symm))
    rw [z];exact old.2.1 hi (sub a.right) v
  have cases' (i) (hi : i ∈ X ∪ verts p l) : i ∈ X ∨ ∃ j ≤ l, p j=i := by
    rcases mem_union.mp hi with z|z
    · exact .inl z
    obtain ⟨j,hj,b⟩ := mem_image.mp z
    exact .inr ⟨j,Nat.le_of_lt_succ (mem_range.mp hj),b⟩
  refine ⟨u,⟨?_,?_,?_⟩,keep⟩
  · intro i hi
    rcases cases' _ hi with v|⟨j,hj,rfl⟩
    · rw [keep _ v];exact old.1 _ v
    rw [on _ hj];exact (mem_sdiff.mp (t.sub _ hj)).1
  · intro i hi j hj e
    rcases cases' _ hi with v|⟨k,hk,rfl⟩ <;> rcases cases' _ hj with w|⟨d,hd,rfl⟩
    · rw [keep _ v,keep _ w] at e;exact old.2.1 v w e
    · exact cross _ v _ hd e
    · exact (cross _ w _ hk e.symm).symm
    rw [on _ hk,on _ hd] at e
    exact congrArg p (t.inj (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) e)
  intro i hi j hj ij k hk z hz kz e
  have col (v) (hv : v ∈ X) (w) (hw : w ∈ X) : c (u v) (u w) ∈ F := by
    rw [keep v hv,keep w hw];exact ink _ hv _ hw
  rcases a.cover i hi j hj ij with ⟨v,w⟩|aa <;> rcases a.cover k hk z hz kz with ⟨d,m⟩|bb
  · rw [keep _ v,keep _ w,keep _ d,keep _ m] at e
    exact old.2.2 _ v _ w ij _ d _ m kz e
  · obtain ⟨n,hn,eq,_⟩ := pathColour sym on bb
    exact (t.ok _ hn (eq ▸ e ▸ col _ v _ w)).elim
  · obtain ⟨n,hn,eq,_⟩ := pathColour sym on aa
    exact (t.ok _ hn (eq ▸ e.symm ▸ col _ d _ m)).elim
  obtain ⟨n,hn,d,pair⟩ := pathColour sym on aa
  obtain ⟨m,hm,b,other⟩ := pathColour sym on bb
  have same := t.diff (mem_range.mpr hn) (mem_range.mpr hm) (d.symm.trans (e.trans b))
  subst m
  rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases other with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp

end Rainbow.Crossing
