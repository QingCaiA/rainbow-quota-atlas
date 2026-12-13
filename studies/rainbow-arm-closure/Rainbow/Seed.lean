import Rainbow.Fork
import Rainbow.ThreeChain
import Rainbow.Bouquet

/-! The seven vertices are labelled exactly as in Graph.Chain.
We add 456 first and 201 last, retaining 2 for subsequent petals. -/
open Finset
namespace Rainbow.ChainRate
variable {V C : Type*} [DecidableEq V] [DecidableEq C] {c : V → V → C}
  {S : Finset V} {h : ℕ}

noncomputable def middle : Finset (Fin 7) := {2,4,3}
noncomputable def centre : Finset (Fin 7 × Fin 7) := {(2,4),(2,3),(4,3)}
noncomputable def right (i : ℕ) : Fin 7 := if i=1 then 5 else if i=2 then 6 else 4
noncomputable def left (i : ℕ) : Fin 7 := if i=1 then 0 else if i=2 then 1 else 2
noncomputable def spine : Finset (Fin 7 × Fin 7) :=
  centre ∪ ringEdges 3 right ∪ ringEdges 3 left

theorem certificate : Graph.Covers Graph.Chain univ spine ∧ Graph.Oriented spine ∧
    spine.card = 9 := by
  unfold Graph.Covers Graph.Oriented
  decide

omit [DecidableEq V] [DecidableEq C] in
private lemma first {w y z : V} (hw : w ∈ S) (p : Blade c S w (y,z)) :
    ∃ f : Fin 7 → V, f 2 = w ∧ f 4 = y ∧ f 3 = z ∧ (∀ x ∈ middle, f x ∈ S) ∧
      Set.InjOn f ↑middle ∧ Set.InjOn (tint c f) ↑centre := by
  let f := fun x : Fin 7 => if x = 2 then w else if x = 4 then y else z
  have wy : w ≠ y := p.vl
  have wz : w ≠ z := p.vr
  have yz : y ≠ z := p.lr
  have cd : c w y ≠ c w z := p.spokes
  have ce : c w y ≠ c y z := p.first
  have cf : c w z ≠ c y z := p.second
  refine ⟨f,rfl,rfl,rfl,?_,?_,?_⟩
  · intro x hx
    simp only [middle,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · exact hw
    · exact p.left
    · exact p.right
  · intro x hx u hu e
    simp only [middle,mem_coe,mem_insert,mem_singleton] at hx hu
    rcases hx with rfl|rfl|rfl <;> rcases hu with rfl|rfl|rfl <;>
      first | rfl | exact (wy e).elim | exact (wy e.symm).elim | exact (wz e).elim | exact (wz e.symm).elim | exact (yz e).elim | exact (yz e.symm).elim
  · intro x hx u hu e
    simp only [centre,mem_coe,mem_insert,mem_singleton] at hx hu
    rcases hx with rfl|rfl|rfl <;> rcases hu with rfl|rfl|rfl <;>
      first | rfl | exact (cd e).elim | exact (cd e.symm).elim | exact (ce e).elim | exact (ce e.symm).elim | exact (cf e).elim | exact (cf e.symm).elim

private lemma first_right {w y z : V} (hw : w ∈ S) (p : Blade c S w (y,z))
    (r : RootCycle c (S \ {w,z}) {c w y,c w z,c y z} y 3) :
    ∃ g : Fin 7 → V, g 2 = w ∧ (∀ x ∈ middle ∪ (range 3).image right, g x ∈ S) ∧
      Set.InjOn g ↑(middle ∪ (range 3).image right) ∧
      Set.InjOn (tint c g) ↑(centre ∪ ringEdges 3 right) := by
  obtain ⟨f,fw,fy,fz,loc,vf,ef⟩ := first hw p
  obtain ⟨v,v0,vc,vi,ei,mem⟩ := r
  have inj : Set.InjOn right ↑(range 3) := by
    intro i hi j hj eq
    simp only [mem_coe,mem_range] at hi hj
    unfold right at eq
    split_ifs at eq <;> omega
  have fresh : ∀ i < 3, i ≠ 0 → right i ∉ middle := by
    intro i hi ni
    rcases (show i = 1 ∨ i = 2 by omega) with rfl|rfl <;> decide
  obtain ⟨g,agree,read⟩ := glue_maps le_rfl (show right 3 = right 0 from rfl) inj fresh vc
    (v0.trans fy.symm : v 0 = f (right 0))
  refine ⟨g,(agree 2 (by decide)).trans fw,?_,?_,?_⟩
  · intro x hx
    rcases mem_union.mp hx with ho | hn
    · rw [agree _ ho];exact loc x ho
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
    rw [read _ (mem_range.mp hi).le]
    exact (mem_sdiff.mp (mem i (mem_range.mp hi)).1).1
  · apply glue_injection vf agree vi (fun i hi => read i hi.le)
    intro x hx i hi eq
    have out := (mem_sdiff.mp (mem i hi).1).2
    simp only [middle,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · exact (out (mem_insert.mpr (.inl (eq.symm.trans fw)))).elim
    · have zero := vi (mem_range.mpr (by decide : 0 < 3)) (mem_range.mpr hi)
        ((v0.trans fy.symm).trans eq)
      rw [← zero];rfl
    · exact (out (mem_insert.mpr (.inr (mem_singleton.mpr (eq.symm.trans fz))))).elim
  · have ends : ∀ e ∈ centre, e.1 ∈ middle ∧ e.2 ∈ middle := by decide
    refine glue_injection ef (tint_eq ends agree) ei ?_ ?_
    · intro i hi
      change c (g (right i)) (g (right (i+1))) = c (v i) (v (i+1))
      rw [read i hi.le,read (i+1) hi]
    intro e he i hi eq
    apply ((mem i hi).2 _).elim
    rw [← eq]
    simp only [centre,mem_insert,mem_singleton] at he
    rcases he with rfl|rfl|rfl <;> simp [tint,fw,fy,fz]

theorem seed_placed (hh : 14 ≤ h) (a : Fork c S h) :
    ∃ f : Fin 7 → V, RootSupply c S (f 2) h ∧ (∀ x, f x ∈ S) ∧
      Function.Injective f ∧ Set.InjOn (tint c f) ↑spine := by
  obtain ⟨w,hw,rw,y,z,p,r⟩ := a
  obtain ⟨g,gw,loc,vg,eg⟩ := first_right hw p r
  let X := middle ∪ (range 3).image right
  let E := centre ∪ ringEdges 3 right
  have inj : Set.InjOn left ↑(range 3) := by
    intro i hi j hj eq
    simp only [mem_coe,mem_range] at hi hj
    unfold left at eq
    split_ifs at eq <;> omega
  have fresh : ∀ i < 3, i ≠ 0 → left i ∉ X := by
    intro i hi ni
    rcases (show i = 1 ∨ i = 2 by omega) with rfl|rfl <;> decide
  have root : left 0 ∈ X := by decide
  have sup : RootSupply c S (g (left 0)) h := by change RootSupply c S (g 2) h; rwa [gw]
  obtain ⟨f,stay,wherein,vi,ei⟩ := extend_petal le_rfl (show left 3 = left 0 from rfl) inj
    root fresh (show ∀ e ∈ E, e.1 ∈ X ∧ e.2 ∈ X by decide)
    ((show X.card ≤ 14 by decide).trans hh) ((show E.card ≤ 14 by decide).trans hh)
    (by omega) loc vg eg sup
  have all : X ∪ (range 3).image left = univ := by decide
  rw [all] at vi wherein
  exact ⟨f,by rw [stay 2 root,gw];exact rw,fun x => wherein x (mem_univ _),
    fun _ _ => vi (mem_univ _) (mem_univ _),ei⟩
end Rainbow.ChainRate
