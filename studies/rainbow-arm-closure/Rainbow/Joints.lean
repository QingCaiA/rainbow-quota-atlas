import Rainbow.Roots
import Rainbow.ObserverPair
import Rainbow.Fork

open Finset
namespace Rainbow.Nested
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {c : V → V → C} {S R : Finset V} {v w y z : V} {D : Finset C}

def Avoid (c : V → V → C) (y v z : V) (F : Finset C) :=
  c y v ∉ F ∧ c y z ∉ F ∧ c v z ∉ F

def Rich (c : V → V → C) (S : Finset V) (v : V) :=
  ∀ D : Finset C, D.card ≤ 15 → ∃ y z, Blade c S v (y,z) ∧ Avoid c v y z D

noncomputable def roots (c : V → V → C) (S : Finset V) := by
  classical
  exact S.filter (Rich c S)

omit [DecidableEq V] [DecidableEq C] in
lemma root_mem : v ∈ roots c S ↔ v ∈ S ∧ Rich c S v := by
  classical
  simp [roots]

def Link (c : V → V → C) (S R : Finset V) :=
  ∃ y ∈ S, ∃ v ∈ R, ∃ w ∈ R, ∃ z x,
    Blade c S y (v,z) ∧ Blade c S y (w,x) ∧ Avoid c y w x {c y v,c y z,c v z}

omit [DecidableEq C] in
lemma supply (sym : ∀ x y, c x y = c y x) (a : RootSupply c S v 15) :
    Rich c S v := by
  intro F hf
  obtain ⟨f,z,cl,i,d,m⟩ := a ∅ F (by simp) hf (by simp) 3 le_rfl (by decide)
  subst v
  rw [sdiff_empty] at m
  have h {a b : ℕ} (ha : a < 3) (hb : b < 3) (ne : a ≠ b) : f a ≠ f b :=
    fun e => ne (i (mem_range.mpr ha) (mem_range.mpr hb) e)
  have g {a b : ℕ} (ha : a < 3) (hb : b < 3) (ne : a ≠ b) :
      c (f a) (f (a+1)) ≠ c (f b) (f (b+1)) :=
    fun e => ne (d (mem_range.mpr ha) (mem_range.mpr hb) e)
  have last : c (f 0) (f 2) = c (f 2) (f (2+1)) := by rw [sym,cl]
  refine ⟨f 1,f 2,⟨(m 1 (by decide)).1,(m 2 (by decide)).1,?_,?_,?_,?_,?_,?_⟩,
    (m 0 (by decide)).2,by rw [last];exact (m 2 (by decide)).2,(m 1 (by decide)).2⟩
  · exact h (by decide) (by decide) (by decide)
  · exact h (by decide) (by decide) (by decide)
  · exact h (by decide) (by decide) (by decide)
  · exact ne_of_ne_of_eq (g (a:=0) (b:=2) (by decide) (by decide) (by decide)) last.symm
  · exact g (a:=0) (b:=1) (by decide) (by decide) (by decide)
  · exact ne_of_eq_of_ne last (g (a:=2) (b:=1) (by decide) (by decide) (by decide))

omit [DecidableEq V] in
lemma barriers (sym : ∀ x y, c x y = c y x) (no : ¬ Link c S (roots c S)) :
    ∃ F, (∀ v, (F v : Finset C).card ≤ 15) ∧ Walls c S (roots c S) F := by
  classical
  let R := roots c S
  have each (u : V) : ∃ D : Finset C, D.card ≤ 15 ∧
      (u ∈ S → ∀ v ∈ S, ∀ z ∈ S, (u ∉ R ∨ v ∈ R ∨ z ∈ R) →
        Blade c S u (v,z) → ¬ Avoid c u v z D) := by
    by_cases us : u ∈ S
    · by_cases ur : u ∈ R
      · have aux : ∃ D : Finset C, D.card ≤ 15 ∧
            ∀ v ∈ R, ∀ z, Blade c S u (v,z) → ¬ Avoid c u v z D := by
          by_contra! bad
          obtain ⟨v,r,z,b,_⟩ := bad ∅ (by simp)
          obtain ⟨w,s,x,d,h⟩ := bad {c u v,c u z,c v z}
            ((ChainRate.three_colours ..).trans (by decide))
          exact no ⟨u,us,v,r,w,s,z,x,b,d,h⟩
        obtain ⟨D,sd,g⟩ := aux
        refine ⟨D,sd,?_⟩
        rintro _ v _ z _ (o|r|r) b a
        · exact o ur
        · exact g v r z b a
        · exact g z r v ⟨b.right,b.left,b.vr,b.vl,b.lr.symm,b.spokes.symm,
            by change c u z ≠ c z v;rw [sym z v];exact b.second,
            by change c u v ≠ c z v;rw [sym z v];exact b.first⟩
            ⟨a.2.1,a.1,by rw [sym z v];exact a.2.2⟩
      have n : ¬Rich c S u := fun h => ur (root_mem.mpr ⟨us,h⟩)
      unfold Rich at n
      push_neg at n
      obtain ⟨D,sd,g⟩ := n
      exact ⟨D,sd,fun _ v _ z _ _ => g v z⟩
    exact ⟨∅,by simp,fun h => (us h).elim⟩
  choose F f g using each
  refine ⟨F,f,?_⟩
  intro u hu v hv z hz r b
  by_contra! bad
  exact g u hu v hv z hz r b bad
end Rainbow.Nested
