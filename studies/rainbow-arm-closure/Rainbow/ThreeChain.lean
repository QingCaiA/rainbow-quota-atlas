import Rainbow.Graph
import Rainbow.ModuleColor
import Rainbow.Return

/-!
# Three triangles in a chain

The middle triangle has two different cut vertices. Both would have
to lie in the twin set, whereas every rainbow triangle in such a
partition has exactly one vertex in that set.
-/

open Finset
namespace Rainbow

/-- Connected cacti constructed from one vertex. Attach either one
leaf or a simple cycle at any old vertex. The index counts the cycle
attachments. Each edge is recorded in just one direction. -/
inductive Cactus {W : Type*} [DecidableEq W] :
    ℕ → Finset W → Finset (W × W) → Prop
  | point (x : W) : Cactus 0 {x} ∅
  | leaf {n X E} (old : Cactus n X E) {x y : W} (parent : x ∈ X)
      (fresh : y ∉ X) : Cactus n (insert y X) (insert (x,y) E)
  | cycle {n X E} (old : Cactus n X E) {l : ℕ} (hl : 3 ≤ l) (a : ℕ → W)
      (cl : a l = a 0) (inj : Set.InjOn a ↑(range l))
      (root : a 0 ∈ X) (fresh : ∀ i < l, i ≠ 0 → a i ∉ X) :
      Cactus (n+1) (X ∪ (range l).image a) (E ∪ ringEdges l a)

namespace Graph

/-- The cliques on 012, 234 and 456, with no other edges. -/
def Chain (x y : Fin 7) : Prop :=
  x ≠ y ∧ ((x.val ≤ 2 ∧ y.val ≤ 2) ∨
    (2 ≤ x.val ∧ x.val ≤ 4 ∧ 2 ≤ y.val ∧ y.val ≤ 4) ∨
    (4 ≤ x.val ∧ 4 ≤ y.val))

noncomputable instance : DecidableRel Chain := fun x y => by unfold Chain; infer_instance

theorem chain_sym (x y : Fin 7) (e : Chain x y) : Chain y x := by
  unfold Chain at *
  omega

theorem chain_loop (x : Fin 7) : ¬ Chain x x := fun h => h.1 rfl

private noncomputable def triple {W : Type*} (x y z : W) (i : ℕ) : W :=
  if i = 1 then y else if i = 2 then z else x

private theorem attach_three {W : Type*} [DecidableEq W] {n : ℕ}
    {X : Finset W} {E : Finset (W × W)} (p : Cactus n X E)
    (x y z : W) (hx : x ∈ X) (hy : y ∉ X) (hz : z ∉ X) (ne : y ≠ z) :
    Cactus (n+1) (insert z (insert y X))
      (insert (z,x) (insert (y,z) (insert (x,y) E))) := by
  have xy : x ≠ y := fun e => hy (e ▸ hx)
  have xz : x ≠ z := fun e => hz (e ▸ hx)
  have inj : Set.InjOn (triple x y z) ↑(range 3) := by
    intro i hi j hj eq
    have ii : i = 0 ∨ i = 1 ∨ i = 2 := by have := mem_range.mp hi; omega
    have jj : j = 0 ∨ j = 1 ∨ j = 2 := by have := mem_range.mp hj; omega
    rcases ii with rfl|rfl|rfl <;> rcases jj with rfl|rfl|rfl <;>
      first | rfl | exact (xy eq).elim | exact (xy eq.symm).elim
            | exact (xz eq).elim | exact (xz eq.symm).elim
            | exact (ne eq).elim | exact (ne eq.symm).elim
  have grow := p.cycle (l := 3) le_rfl (triple x y z) rfl inj hx (by
    intro i hi hi0
    rcases (show i=1 ∨ i=2 by omega) with rfl|rfl
    · exact hy
    · exact hz)
  have r : range 3 = {0,1,2} := by decide
  have vertices : X ∪ (range 3).image (triple x y z) = insert z (insert y X) := by
    ext u
    simp only [r, image_insert, image_singleton, mem_union, mem_insert, mem_singleton]
    change u ∈ X ∨ u = x ∨ u = y ∨ u = z ↔ _
    by_cases h : u = x
    · subst u; simp [hx]
    · simp only [h,false_or]
      tauto
  have edges : E ∪ ringEdges 3 (triple x y z) =
      insert (z,x) (insert (y,z) (insert (x,y) E)) := by
    ext e
    simp only [ringEdges,r,image_insert,image_singleton,mem_union,mem_insert,mem_singleton]
    change e ∈ E ∨ e = (x,y) ∨ e = (y,z) ∨ e = (z,x) ↔ _
    tauto
  rwa [vertices,edges] at grow

/-- Checked construction and oriented cover of the undirected chain. -/
theorem chain_cactus : ∃ E, Cactus 3 (univ : Finset (Fin 7)) E ∧
    Covers Chain univ E ∧ Oriented E := by
  have a := attach_three (Cactus.point (0 : Fin 7)) 0 1 2 (by decide) (by decide)
    (by decide) (by decide)
  have b := attach_three a 2 3 4 (by decide) (by decide) (by decide) (by decide)
  have d := attach_three b 4 5 6 (by decide) (by decide) (by decide) (by decide)
  have all : ({6,5,4,3,2,1,0} : Finset (Fin 7)) = univ := by decide
  rw [all] at d
  refine ⟨_,d,?_,?_⟩
  · unfold Covers
    decide
  · unfold Oriented
    decide

/-- Every image of a cut vertex shared by two edge-disjoint triangles
must belong to Y. The middle triangle would contain both such vertices. -/
theorem chain_free {V C : Type*} [Fintype V] [DecidableEq V]
    {c : V → V → C} {Y : Finset V}
    (sym : ∀ x y, c x y = c y x) (p : TwinPartition c Y) :
    ¬ Copy c univ Chain := by
  classical
  rintro ⟨f,inj,rain⟩
  have sep {i j : Fin 7} (h : Chain i j) : f i ≠ f j :=
    fun eq => h.1 (inj (mem_univ _) (mem_univ _) eq)
  have uniq {x y z : Fin 7} (xy : Chain x y) (xz : Chain x z) (ne : y ≠ z) :
      c (f x) (f y) ≠ c (f x) (f z) := by
    intro eq
    rcases rain _ (mem_univ _) _ (mem_univ _) xy _ (mem_univ _) _ (mem_univ _) xz eq
      with h | h
    · exact ne h.2
    · exact xz.1 h.1
  have ring {x y z : Fin 7} (xy : Chain x y) (xz : Chain x z) (yz : Chain y z)
      {T : Finset V} (hx : f x ∈ T) (hy : f y ∈ T) (hz : f z ∈ T) :
      RingIn c T ∅ 3 := by
    have d : c (f y) (f z) ≠ c (f x) (f y) := by
      rw [sym (f x) (f y)]
      exact uniq yz (chain_sym _ _ xy) xz.1.symm
    obtain ⟨g,path,g0,g2,cols,_⟩ := seed hx hy (sep xy) (F := ∅) (by simp) hz
      (sep xz) (sep yz) (by simp) d
    apply path.close (by simp)
    rw [g0,g2,cols,mem_insert,mem_singleton]
    rintro (e|e)
    · rw [sym (f y) (f z)] at e
      exact uniq (chain_sym _ _ xz) (chain_sym _ _ yz) xy.1 e
    · rw [sym (f z) (f x)] at e
      exact uniq xz xy yz.1.symm e
  have one {x y z : Fin 7} (xy : Chain x y) (xz : Chain x z)
      (ne : y ≠ z) (out : f x ∉ Y) (hy : f y ∈ Y) (hz : f z ∈ Y) : False :=
    uniq xy xz ne (p.1 _ out _ hy _ hz)
  have some_in {x y z : Fin 7} (xy : Chain x y) (xz : Chain x z) (yz : Chain y z)
      (out : f x ∉ Y) : f y ∈ Y ∨ f z ∈ Y := by
    by_contra! miss
    exact p.2.2 3 le_rfl (ring xy xz yz (mem_sdiff.mpr ⟨mem_univ _,out⟩)
      (mem_sdiff.mpr ⟨mem_univ _,miss.1⟩) (mem_sdiff.mpr ⟨mem_univ _,miss.2⟩))
  have hub (x a b d e : Fin 7)
      (left : Chain x a ∧ Chain x b ∧ Chain a b)
      (right : Chain x d ∧ Chain x e ∧ Chain d e)
      (dis : a ≠ d ∧ a ≠ e ∧ b ≠ d ∧ b ≠ e) : f x ∈ Y := by
    by_contra out
    obtain ⟨xa,xb,ab⟩ := left
    obtain ⟨xd,xe,de⟩ := right
    obtain ⟨ad,ae,bd,be⟩ := dis
    rcases some_in xa xb ab out with ha | hb <;> rcases some_in xd xe de out with hd | he
    · exact one xa xd ad out ha hd
    · exact one xa xe ae out ha he
    · exact one xb xd bd out hb hd
    · exact one xb xe be out hb he
  have h2 := hub 2 0 1 3 4 (by decide) (by decide) (by decide)
  have h4 := hub 4 2 3 5 6 (by decide) (by decide) (by decide)
  by_cases h3 : f 3 ∈ Y
  · exact p.2.1 3 le_rfl (ring (by decide) (by decide) (by decide) h2 h3 h4)
  · exact one (by decide) (by decide) (by decide) h3 h2 h4

end Graph
end Rainbow
