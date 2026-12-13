import Rainbow.Basic

/-! Iterated leaf deletion on the edges joining two triangle hubs.
The initial predicates adapt Triangle88 and Double88 from rainbow-coherent-cores.
The third point of a witnessing triangle need not survive any of the deletions. -/

open Finset
namespace Rainbow.PruneRank
variable {W U : Type*} {S : Finset W} {T : Finset U} {G : W → W → Prop}
  {H : U → U → Prop} {x y z : W} {d b : ℕ}

def Triangle (S : Finset W) (G : W → W → Prop) (x y z : W) :=
  x ∈ S ∧ y ∈ S ∧ z ∈ S ∧ G x y ∧ G x z ∧ G y z

def Hub (S : Finset W) (G : W → W → Prop) (x : W) :=
  x ∈ S ∧ ¬ ∃ w ∈ S, ∀ y z, Triangle S G x y z → w=y ∨ w=z

def Toll (S : Finset W) (G : W → W → Prop) (x y : W) :=
  Hub S G x ∧ Hub S G y ∧ ∃ z, Triangle S G x y z

def Branch (R : W → W → Prop) (x : W) :=
  ∃ y z, y ≠ z ∧ R x y ∧ R x z

noncomputable def Peels (S : Finset W) (G : W → W → Prop) (d : ℕ) : W → W → Prop :=
  Nat.rec (motive := fun _ => W → W → Prop) (Toll S G)
    (fun _ R x y => R x y ∧ Branch R x ∧ Branch R y) d

def Unique (S : Finset W) (G : W → W → Prop) (d : ℕ) :=
  ∀ x y z w, Peels S G d x y → Peels S G d z w → (x=z ∧ y=w) ∨ (x=w ∧ y=z)

lemma step : Peels S G (d+1) x y ↔
    Peels S G d x y ∧ Branch (Peels S G d) x ∧ Branch (Peels S G d) y := Iff.rfl

lemma Peels.earlier (e : Peels S G d x y) (h : b ≤ d) : Peels S G b x y := by
  induction h with
  | refl => exact e
  | step _ ih => exact ih (step.mp e).1

lemma Peels.start (e : Peels S G d x y) : Toll S G x y :=
  e.earlier (Nat.zero_le d)

lemma Peels.edge (e : Peels S G d x y) : G x y :=
  e.start.2.2.elim fun _ t => t.2.2.2.1

lemma Unique.later (h : Unique S G b) (le : b ≤ d) : Unique S G d :=
  fun _ _ _ _ a c => h _ _ _ _ (a.earlier le) (c.earlier le)

lemma Triangle.lift (a : Triangle S G x y z) (f : W → U) (sub : ∀ x ∈ S, f x ∈ T)
    (map : ∀ x ∈ S, ∀ y ∈ S, G x y → H (f x) (f y)) : Triangle T H (f x) (f y) (f z) := by
  obtain ⟨u,v,w,p,q,r⟩ := a
  exact ⟨sub _ u,sub _ v,sub _ w,map _ u _ v p,map _ u _ w q,map _ v _ w r⟩

lemma Hub.lift (a : Hub S G x) (f : W → U) (inj : Set.InjOn f ↑S)
    (sub : ∀ x ∈ S, f x ∈ T) (map : ∀ x ∈ S, ∀ y ∈ S, G x y → H (f x) (f y)) :
    Hub T H (f x) := by
  refine ⟨sub _ a.1,?_⟩
  rintro ⟨w,_,hit⟩
  apply a.2
  by_cases ex : ∃ v ∈ S, w = f v
  · obtain ⟨v,hv,rfl⟩ := ex
    exact ⟨v,hv,fun y z t => (hit _ _ (t.lift f sub map)).imp
      (fun e => inj hv t.2.1 e) (fun e => inj hv t.2.2.1 e)⟩
  refine ⟨x,a.1,?_⟩
  intro y z t
  exact ((hit _ _ (t.lift f sub map)).elim (fun e => ex ⟨y,t.2.1,e⟩)
    (fun e => ex ⟨z,t.2.2.1,e⟩)).elim

theorem Peels.lift (a : Peels S G d x y) (f : W → U) (inj : Set.InjOn f ↑S)
    (sub : ∀ x ∈ S, f x ∈ T) (map : ∀ x ∈ S, ∀ y ∈ S, G x y → H (f x) (f y)) :
    Peels T H d (f x) (f y) := by
  induction d generalizing x y with
  | zero =>
    obtain ⟨hx,hy,z,t⟩ := a.start
    exact ⟨hx.lift f inj sub map,hy.lift f inj sub map,f z,t.lift f sub map⟩
  | succ d ih =>
    have side (u : W) (h : Branch (Peels S G d) u) : Branch (Peels T H d) (f u) := by
      obtain ⟨v,w,ne,l,r⟩ := h
      exact ⟨f v,f w,fun e => ne (inj l.start.2.1.1 r.start.2.1.1 e),ih l,ih r⟩
    obtain ⟨e,l,r⟩ := step.mp a
    exact step.mpr ⟨ih e,side _ l,side _ r⟩

/-- A nonempty subgraph of minimum degree at least two in the initial edge relation. -/
def Persistent (S : Finset W) (G : W → W → Prop) :=
  ∃ A ⊆ S, A.Nonempty ∧ ∀ x ∈ A, ∃ y ∈ A, ∃ z ∈ A,
    y ≠ z ∧ Toll S G x y ∧ Toll S G x z

theorem Persistent.many (h : Persistent S G) (d : ℕ) : ¬ Unique S G d := by
  obtain ⟨A,_,⟨x,hx⟩,deg⟩ := h
  have keep (i : ℕ) (u v : W) (hu : u ∈ A) (hv : v ∈ A) (e : Toll S G u v) :
      Peels S G i u v := by
    induction i generalizing u v with
    | zero => exact e
    | succ i ih =>
      have side (t) (ht : t ∈ A) : Branch (Peels S G i) t := by
        obtain ⟨y,hy,z,hz,ne,l,r⟩ := deg t ht
        exact ⟨y,z,ne,ih _ _ ht hy l,ih _ _ ht hz r⟩
      exact step.mpr ⟨ih _ _ hu hv e,side _ hu,side _ hv⟩
  obtain ⟨y,hy,z,hz,ne,l,r⟩ := deg x hx
  intro unique
  exact ne ((unique x y x z (keep d x y hx hy l) (keep d x z hx hz r)).elim
    (fun e => e.2) (fun e => e.2.trans e.1))

theorem persistent_iff : Persistent S G ↔ ¬ Unique S G (S.card+1) := by
  classical
  refine ⟨fun h => h.many _,?_⟩
  intro bad
  by_contra no
  let A := fun i => S.filter (Branch (Peels S G i))
  have down (i : ℕ) : A (i+1) ⊆ A i := by
    intro x hx
    obtain ⟨m,y,z,ne,l,r⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨m,y,z,ne,(step.mp l).1,(step.mp r).1⟩
  have shrink (i : ℕ) (p : (A (i+1)).Nonempty) : (A (i+1)).card < (A i).card := by
    refine card_lt_card ⟨down i,?_⟩
    intro up
    refine no ⟨A i,filter_subset ..,p.mono (down i),?_⟩
    intro x hx
    obtain ⟨_,y,z,ne,l,r⟩ := mem_filter.mp (up hx)
    exact ⟨y,mem_filter.mpr ⟨l.start.2.1.1,(step.mp l).2.2⟩,
      z,mem_filter.mpr ⟨r.start.2.1.1,(step.mp r).2.2⟩,ne,l.start,r.start⟩
  have bound (i : ℕ) (p : (A i).Nonempty) : (A i).card + i ≤ S.card := by
    induction i with
    | zero => exact card_le_card (filter_subset ..)
    | succ i ih =>
      have := ih (p.mono (down i))
      have := shrink i p
      omega
  apply bad
  intro x y z w e _
  have mem : x ∈ A S.card := mem_filter.mpr ⟨e.start.1.1,(step.mp e).2.1⟩
  have pos := card_pos.mpr (show (A S.card).Nonempty from ⟨x,mem⟩)
  have := bound S.card ⟨x,mem⟩
  omega

theorem persistent_all : Persistent S G ↔ ∀ d, ¬ Unique S G d :=
  ⟨Persistent.many,fun h => persistent_iff.mpr (h _)⟩

end Rainbow.PruneRank

namespace Rainbow.PruneRank.Compute
variable {W : Type*} [DecidableEq W] {S : Finset W} {G : W → W → Prop}
  [DecidableRel G] {x y : W} {d : ℕ}

/-- Finite Boolean implementation. It requires only vertex equality and adjacency tests. -/
noncomputable def hub (S : Finset W) (G : W → W → Prop) [DecidableRel G] (x : W) : Bool :=
  decide (x ∈ S ∧ ¬ ∃ w ∈ S, ∀ y ∈ S, ∀ z ∈ S,
    G x y → G x z → G y z → w=y ∨ w=z)

noncomputable def initial (S : Finset W) (G : W → W → Prop) [DecidableRel G] :=
  (S ×ˢ S).filter fun p => hub S G p.1 ∧ hub S G p.2 ∧
    ∃ z ∈ S, G p.1 p.2 ∧ G p.1 z ∧ G p.2 z

noncomputable def two (S : Finset W) (R : Finset (W × W)) (x : W) : Bool :=
  decide (∃ y ∈ S, ∃ z ∈ S, y ≠ z ∧ (x,y) ∈ R ∧ (x,z) ∈ R)

noncomputable def advance (S : Finset W) (R : Finset (W × W)) :=
  R.filter fun e => two S R e.1 ∧ two S R e.2

noncomputable def scan (S : Finset W) (G : W → W → Prop) [DecidableRel G] (d : ℕ) :=
  (advance S)^[d] (initial S G)

noncomputable def check (S : Finset W) (G : W → W → Prop) [DecidableRel G] (d : ℕ) : Bool :=
  decide (∀ e ∈ scan S G d, ∀ a ∈ scan S G d, e=a ∨ e=a.swap)

lemma hub_iff : hub S G x = true ↔ Hub S G x := by
  rw [hub,decide_eq_true_eq]
  constructor
  · rintro ⟨a,b⟩
    refine ⟨a,?_⟩
    rintro ⟨w,m,p⟩
    exact b ⟨w,m,fun y hy z hz g h l => p y z ⟨a,hy,hz,g,h,l⟩⟩
  rintro ⟨a,b⟩
  refine ⟨a,?_⟩
  rintro ⟨w,m,p⟩
  exact b ⟨w,m,fun y z t => p y t.2.1 z t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2⟩

lemma initial_iff : (x,y) ∈ initial S G ↔ Toll S G x y := by
  simp only [initial,mem_filter,mem_product,hub_iff]
  constructor
  · rintro ⟨⟨a,b⟩,l,r,z,w,e⟩
    exact ⟨l,r,z,a,b,w,e⟩
  rintro ⟨l,r,z,a,b,w,e⟩
  exact ⟨⟨a,b⟩,l,r,z,w,e⟩

theorem scan_iff : (x,y) ∈ scan S G d ↔ Peels S G d x y := by
  induction d generalizing x y with
  | zero => exact initial_iff
  | succ d ih =>
    have side (u : W) : two S (scan S G d) u = true ↔ Branch (Peels S G d) u := by
      rw [two,decide_eq_true_eq]
      constructor
      · rintro ⟨v,_,w,_,ne,l,r⟩
        exact ⟨v,w,ne,ih.mp l,ih.mp r⟩
      rintro ⟨v,w,ne,l,r⟩
      exact ⟨v,l.start.2.1.1,w,r.start.2.1.1,ne,ih.mpr l,ih.mpr r⟩
    have eq : scan S G (d+1) = advance S (scan S G d) := Function.iterate_succ_apply' ..
    rw [eq,advance,mem_filter,step]
    exact and_congr ih (and_congr (side x) (side y))

theorem check_iff : check S G d = true ↔ Unique S G d := by
  rw [check,decide_eq_true_eq]
  constructor
  · intro h x y z w a b
    exact (h (x,y) (scan_iff.mpr a) (z,w) (scan_iff.mpr b)).imp Prod.mk.inj Prod.mk.inj
  rintro h ⟨x,y⟩ a ⟨z,w⟩ b
  exact (h x y z w (scan_iff.mp a) (scan_iff.mp b)).imp
    (fun q => Prod.ext q.1 q.2) (fun q => Prod.ext q.1 q.2)

end Rainbow.PruneRank.Compute
