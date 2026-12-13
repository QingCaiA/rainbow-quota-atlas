import Rainbow.Seed
import Rainbow.Fringe
open Finset
namespace Rainbow.ChainRate
variable {W V C : Type*} [DecidableEq W] {X R : Finset W} {D E : Finset (W × W)}
  {j : Fin 7 → W} {c : V → V → C} {h : ℕ} {S : Finset V}

noncomputable def base (j : Fin 7 → W) := (univ : Finset (Fin 7)).image j
noncomputable def edges (j : Fin 7 → W) := spine.image (Prod.map j j)

/-- The old chain, with arbitrarily many cycles attached at vertex 2.
The lengths are independent. A reversal of labels permits vertex 4 instead. -/
inductive Petals (j : Fin 7 → W) : Finset W → Finset (W × W) → Prop
  | start : Petals j (base j) (edges j)
  | add {X E} (old : Petals j X E) {l : ℕ} (hl : 3 ≤ l) (a : ℕ → W)
      (cl : a l = a 0) (inj : Set.InjOn a ↑(range l))
      (root : a 0 = j 2) (fresh : ∀ i < l, i ≠ 0 → a i ∉ X) :
      Petals j (X ∪ (range l).image a) (E ∪ ringEdges l a)

/-- Attach any fixed forest last. -/
def Family (X : Finset W) (G : W → W → Prop) : Prop :=
  ∃ j : Fin 7 → W, ∃ R D E, Function.Injective j ∧ Petals j R D ∧
    ForestOver R D X E ∧ Graph.Covers G X E

lemma chain_member : Family univ Graph.Chain := by
  have b : base (id : Fin 7 → Fin 7) = univ := by simp [base]
  have e : edges (id : Fin 7 → Fin 7) = spine := by
    have a : Prod.map (id : Fin 7 → Fin 7) (id : Fin 7 → Fin 7) = id := rfl
    simp [edges,a]
  refine ⟨id,univ,spine,spine,Function.injective_id,?_,.start,certificate.1⟩
  have t := Petals.start (j := (id : Fin 7 → Fin 7))
  rwa [b,e] at t

lemma base_mem (j : Fin 7 → W) (x : Fin 7) : j x ∈ base j :=
  mem_image_of_mem _ (mem_univ _)

lemma base_info (ij : Function.Injective j) :
    (edges j).card ≤ 2*(base j).card ∧
    (∀ e ∈ edges j, e.1 ∈ base j ∧ e.2 ∈ base j) ∧ Graph.Oriented (edges j) := by
  refine ⟨?_,?_,?_⟩
  · have eq : (base j).card = 7 := by
      rw [base,card_image_of_injective _ ij,card_univ,Fintype.card_fin]
    exact card_image_le.trans (by rw [eq,certificate.2.2];decide)
  · intro e he
    obtain ⟨⟨x,y⟩,_,rfl⟩ := mem_image.mp he
    exact ⟨base_mem j x,base_mem j y⟩
  intro x y xy yx
  obtain ⟨⟨a,b⟩,ab,h1⟩ := mem_image.mp xy
  obtain ⟨⟨d,e⟩,de,h2⟩ := mem_image.mp yx
  simp only [Prod.map_apply,Prod.mk.injEq] at h1 h2
  have da := ij (h2.1.trans h1.2.symm)
  have eb := ij (h2.2.trans h1.1.symm)
  subst d e
  exact certificate.2.1 _ _ ab de

theorem Petals.general (p : Petals j X E) : Bouquets (base j) (edges j) X E := by
  induction p with
  | start => exact .start
  | add _ hl a cl inj root fresh ih =>
    exact ih.add hl a cl inj (root.symm ▸ base_mem j 2) fresh

variable [DecidableEq V] [DecidableEq C]

theorem Petals.place (p : Petals j X E) (ij : Function.Injective j)
    (hh : 14 ≤ h) (size : X.card*2 ≤ h) (a : Fork c S h) :
    ∃ f : W → V, RootSupply c S (f (j 2)) h ∧ (∀ x ∈ X, f x ∈ S) ∧
      Set.InjOn f ↑X ∧ Set.InjOn (tint c f) ↑E := by
  induction p with
  | start =>
    obtain ⟨v,r,loc,vi,ei⟩ := seed_placed hh a
    let f := Function.extend j v (fun _ => v 0)
    have read (i : Fin 7) : f (j i) = v i := ij.extend_apply _ _ _
    refine ⟨f,by rwa [read],?_,?_,?_⟩
    · intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      rw [read];exact loc _
    · intro x hx y hy eq
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      obtain ⟨l,_,rfl⟩ := mem_image.mp hy
      rw [read,read] at eq
      exact congrArg j (vi eq)
    intro x hx y hy eq
    obtain ⟨⟨i,l⟩,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨⟨t,u⟩,ht,rfl⟩ := mem_image.mp hy
    simp only [tint,Prod.map_apply,read] at eq
    exact congrArg (Prod.map j j) (ei hi ht eq)
  | @add X E old l hl b cl inj root fresh ih =>
    have oldroot := old.general.mono.1 (base_mem j 2)
    have mem : b 0 ∈ X := by rwa [root]
    have eq := petal_card hl inj mem fresh
    have pos := card_pos.mpr (show X.Nonempty from ⟨_,mem⟩)
    obtain ⟨f,r,loc,vf,ef⟩ := ih (by omega)
    obtain ⟨a0,a1,_⟩ := base_info ij
    obtain ⟨few,prev⟩ := old.general.info a0 a1
    obtain ⟨g,stay,inside,vg,eg⟩ := extend_petal (h:=h) hl cl inj mem fresh prev
      (by omega) (by omega) (by omega) loc vf ef (by rwa [root])
    exact ⟨g,by rwa [stay _ oldroot],inside,vg,eg⟩

variable {G : W → W → Prop}

theorem place_family (p : Family X G) (sc : ∀ x y, c x y = c y x)
    (hh : 14 ≤ h) (size : X.card*2 ≤ h) (a : Fork c (layer c h S h) h) :
    Graph.Copy c X G := by
  obtain ⟨j,R,D,E,ij,pet,t,cov⟩ := p
  obtain ⟨a0,a1,a2⟩ := base_info ij
  obtain ⟨few,prev⟩ := pet.general.info a0 a1
  have ori := t.orient few prev (pet.general.oriented a0 a1 a2)
  have sz := card_le_card t.mono.1
  obtain ⟨f,_,loc,vf,ef⟩ := pet.place ij hh (by omega) a
  have ne : (layer c h S h).Nonempty := ⟨_,loc _ (pet.general.mono.1 (base_mem j 2))⟩
  obtain ⟨g,_,vg,eg⟩ := fringe_layers t few prev ⟨f,loc,vf,ef⟩ ne 0 (by omega)
  exact (Graph.copy_iff cov ori sc).mpr ⟨g,vg,eg⟩

omit [DecidableEq V] [DecidableEq C] in
theorem contains_chain (p : Family X G) (cp : Graph.Copy c X G) :
    Graph.Copy c univ Graph.Chain := by
  obtain ⟨j,R,D,E,ij,pet,t,cov⟩ := p
  obtain ⟨f,inj,ok⟩ := cp
  have mem (i) := t.mono.1 (pet.general.mono.1 (base_mem j i))
  have edge (x y : Fin 7) (xy : Graph.Chain x y) : G (j x) (j y) := by
    have lift (a b : Fin 7) (e : (a,b) ∈ spine) : (j a,j b) ∈ E :=
      t.mono.2 (pet.general.mono.2 (mem_image_of_mem (Prod.map j j) e))
    apply ((cov _ _).mp _).2.2
    exact ((certificate.1 _ _).mpr ⟨mem_univ _,mem_univ _,xy⟩).imp (lift x y) (lift y x)
  refine ⟨f ∘ j,fun _ _ _ _ eq => ij (inj (mem _) (mem _) eq),?_⟩
  intro x _ y _ xy u _ v _ uv eq
  exact (ok _ (mem x) _ (mem y) (edge _ _ xy) _ (mem u) _ (mem v) (edge _ _ uv) eq).imp
    (fun e => ⟨ij e.1,ij e.2⟩) (fun e => ⟨ij e.1,ij e.2⟩)

end Rainbow.ChainRate
