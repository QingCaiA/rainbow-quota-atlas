import Rainbow.Forcing
import Rainbow.PacketPlan
import Rainbow.Family
import Rainbow.SplitOne
open Finset Filter
namespace Rainbow.ChainRate
variable {k n : ℕ} {W : Type*} [DecidableEq W] {X : Finset W} {G : W → W → Prop}

theorem simultaneous (h : Regular k) (hn : 130*rate k ≤ n)
    (e : Fin k → ℕ) (he : (∑ i, e i) = n.choose 2) :
    ∃ c : Fin n → Fin n → Fin k, Matches e c ∧
      (∃ Y, TwinPartition c Y) ∧ ¬ Graph.Copy c univ Graph.Chain ∧
      ∀ (W : Type*) [DecidableEq W] (X : Finset W) (G : W → W → Prop),
        Graph.Copy c X G → Graph.SplitOne G X := by
  obtain ⟨x,u,eq,_,_,_,p,gw,pay⟩ := plan h hn e he
  obtain ⟨c,m,Y,t⟩ := module_realize h.pos eq p gw pay
  exact ⟨c,m,⟨Y,t⟩,Graph.chain_free m.1 t,fun _ _ _ _ => Graph.copy_split_one t⟩

def Contains (X : Finset W) (G : W → W → Prop) : Prop :=
  ∃ f : Fin 7 → W, Function.Injective f ∧ (∀ x, f x ∈ X) ∧
    ∀ x y, Graph.Chain x y → G (f x) (f y)

omit [DecidableEq W] in
theorem restrict_copy {V C : Type*} {c : V → V → C} (p : Contains X G)
    (a : Graph.Copy c X G) : Graph.Copy c univ Graph.Chain := by
  obtain ⟨f,hf,m,g⟩ := p
  obtain ⟨r,hr,e⟩ := a
  exact ⟨r ∘ f,fun _ _ _ _ h => hf (hr (m _) (m _) h),
    fun x _ y _ xy u _ v _ uv h =>
    (e _ (m x) _ (m y) (g x y xy) _ (m u) _ (m v) (g u v uv) h).imp
      (fun i => ⟨hf i.1,hf i.2⟩) (fun i => ⟨hf i.1,hf i.2⟩)⟩

def Least (X : Finset W) (G : W → W → Prop) (k N : ℕ) : Prop :=
  IsLeast {m | Graph.Universal X G k m} N

def Order (X : Finset W) (G : W → W → Prop) : Prop :=
  ∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop, ∃ N : ℕ,
    Least X G k N ∧ rate k / L < N ∧ (N:ℝ) ≤ 131*rate k

omit [DecidableEq W] in
lemma least_upper (h : Regular k) (up : Graph.Universal X G k ⌈130*rate k⌉₊) :
    ∃ N : ℕ, Least X G k N ∧ (N:ℝ) ≤ 131*rate k := by
  classical
  have ex : ∃ N : ℕ, Graph.Universal X G k N := ⟨_,up⟩
  refine ⟨Nat.find ex,Nat.isLeast_find ex,?_⟩
  have hn : (Nat.find ex : ℝ) ≤ ↑⌈130*rate k⌉₊ := Nat.cast_le.mpr (Nat.find_min' ex up)
  have hr := h.one
  linarith only [hn,hr,Nat.ceil_lt_add_one (by linarith : 0 ≤ 130*rate k)]

theorem obstruction (h : Regular k) (p : Contains X G ∨ ¬ Graph.SplitOne G X) :
    ∃ N : ℕ, IsLeast {m | Graph.Universal X G k m} N ∧ (N:ℝ) ≤ 131*rate k := by
  apply least_upper h
  intro n hn e he
  obtain ⟨c,m,_,no,cut⟩ := simultaneous h ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn)) e he
  exact ⟨c,m.1,m.2,fun cp => p.elim (fun a => no (restrict_copy a cp))
    (fun a => a (cut W X G cp))⟩

theorem family_order (p : Family X G) : Order X G := by
  classical
  obtain ⟨L,pl,low⟩ := forcing (2*X.card+14) (by omega)
  refine ⟨L,pl,?_⟩
  filter_upwards [regular,low] with k h hl
  have up : Graph.Universal X G k ⌈130*rate k⌉₊ := by
    intro n hn e he
    obtain ⟨c,m,_,no,_⟩ := simultaneous.{0} h ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn)) e he
    exact ⟨c,m.1,m.2,fun cp => no (contains_chain p cp)⟩
  obtain ⟨N,least,bound⟩ := least_upper h up
  refine ⟨N,least,?_,bound⟩
  have hr : 0 < rate k := by linarith only [h.one]
  apply (Nat.floor_lt (by positivity : 0 ≤ rate k/L)).mp
  by_contra! lo
  obtain ⟨w,ws,_,hit⟩ := hl
  obtain ⟨c,sc,m,free⟩ := least.1 _ lo w ws
  exact free (place_family p sc (by omega) (by omega) (hit c ⟨sc,m⟩))

/-- Same undirected graph, same quantifiers, now with matching bounds. -/
theorem chain_order :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop, ∃ N : ℕ,
      IsLeast {m | Graph.Universal univ Graph.Chain k m} N ∧
      ((k:ℝ)^4 / Real.log k)^((1:ℝ)/3) / L < N ∧
      (N:ℝ) ≤ 131*((k:ℝ)^4 / Real.log k)^((1:ℝ)/3) := by
  obtain ⟨L,pos,ev⟩ := family_order chain_member
  refine ⟨L,pos,?_⟩
  filter_upwards [regular,ev] with k h e
  rwa [← formula h]
end Rainbow.ChainRate
