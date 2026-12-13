import Rainbow.Bounds111

/-! Separate implication directions. A routing witness gives a lower
bound, irrespective of whether matching upper witnesses are present. -/
open Finset Filter
namespace Rainbow.ArmClosure
open Ranks PruneRank Spectrum Profile Crossing
open Substitution (Exact HasPower exactOf power)
variable {W Z : Type*} {X : Finset W} {H : W → W → Prop} {U : Finset Z} {J : Z → Z → Prop}
    {P : Profile} {G : ℕ → ℕ → Prop} {r d : ℕ} {D E : Finset ℕ}

def Inside (X : Finset W) (H : W → W → Prop) (U : Finset Z) (J : Z → Z → Prop) :=
  ∃ f : W → Z, (∀ i ∈ X, f i ∈ U) ∧ Set.InjOn f ↑X ∧
    ∀ i ∈ X, ∀ j ∈ X, H i j → J (f i) (f j)

theorem Inside.restrict {V C : Type*} {c : V → V → C}
    (h : Inside X H U J) (g : Graph.Copy c U J) : Graph.Copy c X H := by
  obtain ⟨f,mem,inj,edges⟩ := h
  obtain ⟨p,pi,rain⟩ := g
  refine ⟨p ∘ f,fun _ a _ b e => inj a b (pi (mem _ a) (mem _ b) e),?_⟩
  intro i a j b e u l v t m same
  rcases rain _ (mem _ a) _ (mem _ b) (edges i a j b e) _ (mem _ l) _ (mem _ t)
    (edges u l v t m) same with z|z
  · exact .inl ⟨inj a l z.1,inj b t z.2⟩
  exact .inr ⟨inj a t z.1,inj b l z.2⟩

def Forced (X : Finset W) (H : W → W → Prop) (d : ℕ) :=
  ∃ M : ℕ, 0 < M ∧ ∀ᶠ k : ℕ in atTop, ∃ n : ℕ, (k:ℝ)^power d / M ≤ n ∧
    ∃ e : Fin k → ℕ, (∑ i,e i) = n.choose 2 ∧
      (∃ c : Fin n → Fin n → Fin k, Matches e c) ∧
      ∀ c : Fin n → Fin n → Fin k, Matches e c → Graph.Copy c X H

theorem Forced.subgraph (h : Inside X H U J) (g : Forced U J d) : Forced X H d := by
  obtain ⟨M,mp,t⟩ := g
  refine ⟨M,mp,?_⟩
  filter_upwards [t] with k s
  obtain ⟨n,b,e,s,u,v⟩ := s
  exact ⟨n,b,e,s,u,fun c m => h.restrict (v c m)⟩

theorem Forced.lower (g : Forced X H d) :
    ∃ M : ℕ, 0 < M ∧ ∀ᶠ k : ℕ in atTop, ∀ N, Graph.Universal X H k N → (k:ℝ)^power d/M < N := by
  obtain ⟨M,mp,t⟩ := g
  refine ⟨M,mp,?_⟩
  filter_upwards [t] with k s
  obtain ⟨n,b,e,sum,_,v⟩ := s
  intro N many
  refine b.trans_lt (Nat.cast_lt.mpr ?_)
  by_contra! ge
  obtain ⟨c,sc,eq,avoid⟩ := many _ ge e sum
  exact avoid (v c ⟨sc,eq⟩)

theorem finish {C : ℝ} (cp : 0 < C) (up : Upper X H d C) (low : Forced X H d) :
    Exact X H d := by
  apply exactOf cp
  · intro k hk
    obtain ⟨N,h,_⟩ := up k hk
    exact ⟨N,h⟩
  obtain ⟨M,mp,ev⟩ := low.lower
  refine ⟨M,mp,?_⟩
  filter_upwards [ev,eventually_ge_atTop 1] with k z hk
  obtain ⟨N,t,u⟩ := up k hk
  exact ⟨N,t,z _ t.1,u⟩

def Network (P : Profile) (G : ℕ → ℕ → Prop) (D : Finset ℕ) (r : ℕ) :=
  Marked P D ∧ P.Bounded r ∧ (Crossing.Plan D G 5 (range P.q) ∨
    (Forest (range P.q) G ∧ Routes D G (range P.q)))

lemma Network.sub (a : Network P G D r) : D ⊆ range P.q :=
  a.2.2.elim Crossing.Plan.sub (fun b => b.2.sub)

theorem forceOdd (hr : 2 ≤ r) (s : ∀ i j, G i j → G j i) (l : ∀ i, ¬G i i)
    (net : Network P G D r) (few : FewEdges D G) :
    Forced P.vertices (P.Edge G) (2*r+1) := by
  obtain ⟨mk,short,plan|⟨tree,plan⟩⟩ := net
  · obtain ⟨M,mp,ev⟩ := oddVector hr (m:=room P.q) (by unfold room;omega)
      (budget r P.q P.m) P.q
    refine ⟨M,mp,?_⟩
    filter_upwards [ev] with k z
    obtain ⟨x,px,b,e,sum,can,all⟩ := z
    refine ⟨size r x,?_,e,sum,can,?_⟩
    · simpa only [power,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using b
    intro c ok
    have step := all c ok 0 (by omega)
    rw [Nat.sub_zero] at step
    obtain ⟨T,sub,big,can⟩ := step
    have q : P.q < T.card := lt_of_le_of_lt
      (Nat.le_mul_of_pos_right _ (show 0 < quota r x 0 by unfold quota;positivity)) big
    exact network ok.1 mk short plan few (by unfold room;omega) sub q can
  obtain ⟨M,mp,ev⟩ := Crossing.simultaneous hr (h:=room P.q) (by unfold room;omega)
    (budget r P.q P.m) (count P.q)
  refine ⟨M,mp,?_⟩
  filter_upwards [ev] with k z
  obtain ⟨x,px,b,e,sum,can,all⟩ := z
  refine ⟨size r x,?_,e,sum,can,fun c m => Crossing.realize hr px s l tree mk short plan few (all c m)⟩
  simpa only [power,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using b

theorem forceEven (hr : 1 ≤ r) (s : ∀ i j, G i j → G j i) (l : ∀ i, ¬G i i)
    (net : Network P G D r) (tr : Forest D G) :
    Forced P.vertices (P.Edge G) (2*r+2) := by
  obtain ⟨mk,short,plan|⟨tree,_⟩⟩ := net
  · obtain ⟨M,mp,ev⟩ := EvenScale.fiveVector hr (m:=room P.q) (by unfold room;omega)
      (budget r P.q P.m) (count P.q)
    refine ⟨M,mp,?_⟩
    filter_upwards [ev] with k z
    obtain ⟨n,b,e,sum,can,all⟩ := z
    refine ⟨n,?_,e,sum,can,?_⟩
    · simpa only [power,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using b
    intro c ok
    obtain ⟨_,cap,pool⟩ := all c ok
    exact realizeLong s l tr mk short plan cap pool
  simpa only [Forced,power,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using
    Profile.even_lower hr s l tree short

end Rainbow.ArmClosure
