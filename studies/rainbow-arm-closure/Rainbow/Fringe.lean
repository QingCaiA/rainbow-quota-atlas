import Rainbow.Bouquet
import Rainbow.Graph

/-!
# Extending an embedded base by trees

The base may have up to twice as many edges as vertices. One layer
supplies each fresh vertex, including an isolated vertex starting a new
tree. The insertion and orientation arguments extend those of
Rainbow.Embed and Rainbow.EmbedGraph to this edge bound.
-/

namespace Rainbow
open Finset
variable {W V C : Type*} [DecidableEq W]
  {X R : Finset W} {E D : Finset (W × W)}
  {S : Finset V} {c : V → V → C} {h b : ℕ} {B : Finset C}

theorem ForestOver.bounds (p : ForestOver R D X E) (bound : D.card ≤ 2*R.card)
    (ends : ∀ e ∈ D, e.1 ∈ R ∧ e.2 ∈ R) :
    E.card ≤ 2*X.card ∧ ∀ e ∈ E, e.1 ∈ X ∧ e.2 ∈ X := by
  induction p with
  | start => exact ⟨bound,ends⟩
  | @isolated X E _ u fresh ih =>
    rw [card_insert_of_not_mem fresh]
    refine ⟨by have := ih.1; omega, fun e he => ?_⟩
    exact ⟨mem_insert_of_mem (ih.2 e he).1,mem_insert_of_mem (ih.2 e he).2⟩
  | @leaf X E _ x u parent fresh ih =>
    rw [card_insert_of_not_mem fresh]
    refine ⟨(card_insert_le _ _).trans (by have := ih.1; omega),fun e he => ?_⟩
    rcases mem_insert.mp he with rfl | old
    · exact ⟨mem_insert_of_mem parent,mem_insert_self ..⟩
    · exact ⟨mem_insert_of_mem (ih.2 e old).1,mem_insert_of_mem (ih.2 e old).2⟩

theorem ForestOver.orient (p : ForestOver R D X E) (bound : D.card ≤ 2*R.card)
    (ends : ∀ e ∈ D, e.1 ∈ R ∧ e.2 ∈ R) (ori : Graph.Oriented D) :
    Graph.Oriented E := by
  induction p with
  | start => exact ori
  | isolated _ _ ih => exact ih
  | @leaf X E old x u parent fresh ih =>
    have prev := (old.bounds bound ends).2
    intro a b hab hba
    rcases mem_insert.mp hab with m | ho <;> rcases mem_insert.mp hba with n | ko
    · simp only [Prod.mk.injEq] at m n
      exact fresh ((n.1.symm.trans m.2) ▸ parent)
    · have eq : b = u := congrArg Prod.snd m
      exact fresh (eq ▸ (prev _ ko).1)
    · have eq : a = u := congrArg Prod.snd n
      exact fresh (eq ▸ (prev _ ho).1)
    · exact ih a b ho ko

private theorem fringe_insert {I J : Type*} [DecidableEq I] [DecidableEq J]
    {f g : I → J} {s : Finset I} {i : I}
    (old : Set.InjOn f ↑s) (agree : ∀ x ∈ s, g x = f x) (new : g i ∉ s.image f) :
    Set.InjOn g ↑(insert i s) := by
  intro x hx y hy eq
  rcases mem_insert.mp hx with rfl | ox <;> rcases mem_insert.mp hy with rfl | oy
  · rfl
  · exact (new (mem_image.mpr ⟨y,oy,(agree y oy).symm.trans eq.symm⟩)).elim
  · exact (new (mem_image.mpr ⟨x,ox,(agree x ox).symm.trans eq⟩)).elim
  · rw [agree x ox,agree y oy] at eq
    exact old ox oy eq

variable [DecidableEq V]

private theorem fringe_vertex {u : W} {y : V} {f : W → V}
    (fresh : u ∉ X) (inside : ∀ x ∈ X, f x ∈ S) (vf : Set.InjOn f ↑X)
    (hy : y ∈ S) (free : y ∉ X.image f) :
    ∃ g : W → V, (∀ x ∈ X, g x = f x) ∧ g u = y ∧
      (∀ x ∈ insert u X, g x ∈ S) ∧ Set.InjOn g ↑(insert u X) := by
  let g := Function.update f u y
  have same : ∀ x ∈ X, g x = f x :=
    fun x hx => Function.update_of_ne (show x ≠ u from fun eq => fresh (eq ▸ hx)) _ _
  have read : g u = y := Function.update_self ..
  refine ⟨g,same,read,?_,fringe_insert vf same (read.symm ▸ free)⟩
  intro x hx
  rcases mem_insert.mp hx with rfl | old
  · rwa [read]
  · rw [same _ old]
    exact inside _ old

variable [DecidableEq C]

theorem fringe_layers (p : ForestOver R D X E) (bound : D.card ≤ 2*R.card)
    (ends : ∀ e ∈ D, e.1 ∈ R ∧ e.2 ∈ R)
    (base : Placed c (layer c h S h) R D) (seed : (layer c h S h).Nonempty)
    (j : ℕ) (size : j + 2*X.card ≤ h) : Placed c (layer c h S j) X E := by
  induction p generalizing j with
  | start =>
    obtain ⟨f,loc,vf,ef⟩ := base
    exact ⟨f,fun x hx => layer_nested c h S (by omega : j ≤ h) (loc x hx),vf,ef⟩
  | @isolated X E old u fresh ih =>
    rw [card_insert_of_not_mem fresh] at size
    obtain ⟨f,loc,vf,ef⟩ := ih (j+1) (by omega)
    obtain ⟨v,hv⟩ := seed
    have vs := layer_nested c h S (by omega : j+1 ≤ h) hv
    obtain ⟨y,hy,free,_⟩ := layer_next vs (X.image f) ∅
      (card_image_le.trans (by omega)) (by simp)
    obtain ⟨g,same,_,inside,vg⟩ := fringe_vertex fresh
      (fun x hx => layer_nested c h S (Nat.le_succ j) (loc x hx)) vf hy free
    have prev := (old.bounds bound ends).2
    exact ⟨g,inside,vg,ef.congr (fun e he => (tint_eq prev same e he).symm)⟩
  | @leaf X E old x u parent fresh ih =>
    rw [card_insert_of_not_mem fresh] at size
    obtain ⟨f,loc,vf,ef⟩ := ih (j+1) (by omega)
    obtain ⟨few,prev⟩ := old.bounds bound ends
    obtain ⟨y,hy,free,safe⟩ := layer_next (loc x parent) (X.image f) (E.image (tint c f))
      (card_image_le.trans (by omega)) (card_image_le.trans (few.trans (by omega)))
    obtain ⟨g,same,read,inside,vg⟩ := fringe_vertex fresh
      (fun z hz => layer_nested c h S (Nat.le_succ j) (loc z hz)) vf hy free
    refine ⟨g,inside,vg,fringe_insert ef (tint_eq prev same) ?_⟩
    change c (g x) (g u) ∉ _
    rwa [same _ parent,read]

end Rainbow
