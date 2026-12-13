import Rainbow.Fringe
import Rainbow.Peel

/-! A forest in a set of centres. The attachment argument is specialized
from EmbedGraph to the empty initial graph. -/
open Finset
namespace Rainbow.Spectrum
open Graph
variable {W V C : Type*} {G : W → W → Prop} {X : Finset W} {E : Finset (W × W)}
  {S U : Finset V} {c : V → V → C} {b h : ℕ}

/-- Every nonempty induced subgraph has a vertex with at most one neighbour. -/
def Forest (X : Finset W) (G : W → W → Prop) :=
  ∀ T ⊆ X, T.Nonempty → ∃ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, G x y → G x z → y=z

section
variable [DecidableEq W] [DecidableRel G]

private noncomputable def attach (G : W → W → Prop) [DecidableRel G] (X : Finset W)
    (x : W) (D : Finset (W × W)) := D ∪ (X.filter (G x)).image (fun y => (y,x))

private theorem cover_attach (sym : ∀ x y, G x y → G y x) {x : W} (hx : x ∈ X)
    (old : Covers G (X.erase x) E) : Covers G X (attach G X x E) := by
  intro u v
  simp only [attach, mem_union,mem_image,mem_filter,Prod.mk.injEq]
  constructor
  · rintro ((huv | ⟨y,⟨hy,adj⟩,rfl,rfl⟩) | (hvu | ⟨y,⟨hy,adj⟩,rfl,rfl⟩))
    · obtain ⟨mu,mv,adj⟩ := (old u v).mp (Or.inl huv)
      exact ⟨(mem_erase.mp mu).2,(mem_erase.mp mv).2,adj⟩
    · exact ⟨hy,hx,sym _ _ adj⟩
    · obtain ⟨mu,mv,adj⟩ := (old u v).mp (Or.inr hvu)
      exact ⟨(mem_erase.mp mu).2,(mem_erase.mp mv).2,adj⟩
    · exact ⟨hx,hy,adj⟩
  · rintro ⟨mu,mv,adj⟩
    by_cases h : u = x
    · subst u
      exact Or.inr (Or.inr ⟨v,⟨mv,adj⟩,rfl,rfl⟩)
    by_cases k : v = x
    · subst v
      exact Or.inl (Or.inr ⟨u,⟨mu,sym _ _ adj⟩,rfl,rfl⟩)
    exact ((old u v).mpr
      ⟨mem_erase.mpr ⟨h,mu⟩,mem_erase.mpr ⟨k,mv⟩,adj⟩).imp Or.inl Or.inl

private theorem forest_attach (loop : ∀ x, ¬ G x x) {x : W} (hx : x ∈ X)
    (deg : (X.filter (G x)).card ≤ 1) (old : ForestOver ∅ ∅ (X.erase x) E) :
    ForestOver ∅ ∅ X (attach G X x E) := by
  have t := old
  rcases (X.filter (G x)).eq_empty_or_nonempty with empty | ne
  · have t' := t.isolated (not_mem_erase x X)
    rw [insert_erase hx] at t'
    simpa [attach,empty] using t'
  · obtain ⟨y,one⟩ := card_eq_one.mp (le_antisymm deg (card_pos.mpr ne))
    have hy : y ∈ X.filter (G x) := by rw [one]; simp
    obtain ⟨my,adj⟩ := mem_filter.mp hy
    have neq : y ≠ x := fun h => loop x (h ▸ adj)
    have t' := t.leaf (mem_erase.mpr ⟨neq,my⟩) (not_mem_erase x X)
    rw [insert_erase hx] at t'
    simpa [attach,one,Finset.union_comm E] using t'

theorem orientation (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (small : Forest X G) : ∃ E, ForestOver ∅ ∅ X E ∧ Covers G X E := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    rcases X.eq_empty_or_nonempty with rfl|ne
    · exact ⟨∅,.start,by simp [Covers]⟩
    obtain ⟨x,hx,one⟩ := small X Subset.rfl ne
    have deg : (X.filter (G x)).card ≤ 1 := card_le_one.mpr fun y hy z hz =>
      one _ (mem_filter.mp hy).1 _ (mem_filter.mp hz).1 (mem_filter.mp hy).2 (mem_filter.mp hz).2
    obtain ⟨E,p,cov⟩ := ih (X.erase x) (erase_ssubset hx)
      (fun T sub => small T (sub.trans (erase_subset x X)))
    exact ⟨_,forest_attach loop hx deg p,cover_attach sym hx cov⟩

end

variable [DecidableEq V] [DecidableEq C]

lemma retained (cap : Caps c U ∅ b (b^2)) (sub : S ⊆ U) (hp : 3 ≤ h) (j : ℕ) :
    S.card ≤ (layer c h S j).card + j*(5*h*b) := by
  induction j with
  | zero => simp [layer]
  | succ j ih =>
    have t := core_loss (cap.sub ((layer_sub c h S j).trans sub) Subset.rfl) hp
      (F:=∅) (by simp)
    change _ ≤ (layer c h S (j+1)).card + 5*h*b at t
    rw [Nat.succ_mul]
    omega

def OnSet (c : V → V → C) (S : Finset V) (X : Finset W) (G : W → W → Prop) :=
  ∃ f : W → V, (∀ x ∈ X, f x ∈ S) ∧ Set.InjOn f ↑X ∧
    ∀ x ∈ X, ∀ y ∈ X, G x y → ∀ u ∈ X, ∀ v ∈ X, G u v →
      c (f x) (f y) = c (f u) (f v) → (x=u ∧ y=v) ∨ (x=v ∧ y=u)

theorem forestCopy (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (small : Forest X G) (cap : Caps c U ∅ b (b^2)) (sub : S ⊆ U) (hp : 3 ≤ h)
    (room : 2*X.card ≤ h) (big : (h*(5*h))*b < S.card) :
    OnSet c S X G := by
  classical
  have pos : (layer c h S h).Nonempty := by
    rw [mul_assoc] at big
    exact card_pos.mp (by have := retained cap sub hp h;omega)
  obtain ⟨v,hv⟩ := pos
  obtain ⟨E,p,cov⟩ := orientation sym loop small
  have base : Placed c (layer c h S h) (∅ : Finset W) ∅ :=
    ⟨fun _ => v,by simp,by simp,by simp⟩
  obtain ⟨f,loc,inj,edge⟩ := fringe_layers p (by simp) (by simp) base ⟨v,hv⟩ 0 (by omega)
  refine ⟨f,loc,inj,?_⟩
  intro x hx y hy a u hu z hz d e
  rcases (cov x y).mpr ⟨hx,hy,a⟩ with l|l <;> rcases (cov u z).mpr ⟨hu,hz,d⟩ with t|t
  · exact .inl (Prod.mk.inj (edge l t e))
  · exact .inr (Prod.mk.inj (edge l t (e.trans (cap.sym ..))))
  · exact .inr (Prod.mk.inj (edge l t ((cap.sym ..).trans e))).symm
  exact .inl (Prod.mk.inj (edge l t ((cap.sym ..).trans (e.trans (cap.sym ..))))).symm

end Rainbow.Spectrum
