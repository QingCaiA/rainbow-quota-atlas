import Rainbow.Join96
import Rainbow.Law92

open Finset Filter
namespace Rainbow.Spectrum
open PruneRank Ranks

variable {W : Type*} {X : Finset W} {H : W → W → Prop} {a b : W} {d r : ℕ}

/-- Adjacent survivors recover the earlier edge test if their edge
lies in a triangle. -/
theorem survives (x : Deep X H d a) (y : Deep X H d b)
    (t : ∃ z, Triangle X H a b z) : Peels X H d a b := by
  induction d generalizing a b with
  | zero => exact ⟨x.hub,y.hub,t⟩
  | succ d ih =>
    have side (u) (h : Deep X H (d+1) u) : Branch (Peels X H d) u := by
      obtain ⟨g,v,w,ne,⟨hv,m⟩,hw,n⟩ := deep_step.mp h
      exact ⟨v,w,ne,ih g hv m,ih g hw n⟩
    exact step.mpr ⟨ih (deep_step.mp x).1 (deep_step.mp y).1 t,side _ x,side _ y⟩

def EvenLaw (X : Finset W) (H : W → W → Prop) (r : ℕ) :=
  ∃ D : ℕ, 0 < D ∧ ∀ᶠ k : ℕ in atTop, ∃ N : ℕ,
    Start X H k N ∧ (k:ℝ)^(1+1/(2*(r:ℝ)+2))/D < N ∧
    (N:ℝ) ≤ (16*(r:ℝ)+19)*(k:ℝ)^(1+1/(2*(r:ℝ)+2))

namespace Profile
variable {P : Profile} {G : ℕ → ℕ → Prop} {i k : ℕ}

theorem odd_conflict (hr : 2 ≤ r) (t : P.Twin r i) :
    ¬ PruneRank.Unique P.vertices (P.Edge G) (r-2) := by
  obtain ⟨mid,arms⟩ := t.survive (G:=G) (d:=r-2) (by omega)
  have link (a) (ha : a < P.m) (e : P.parent a = i) (f : r ≤ P.len a) :
      Peels P.vertices (P.Edge G) (r-2) (base i) (a,2) := by
    apply survives mid _ ⟨_,firstTriangle ha e (by omega)⟩
    simpa [atArm] using arms a ha e 1 (by omega)
  obtain ⟨a,ha,b,hb,ne,l,g,u,v⟩ := t
  intro only
  have h := only _ _ _ _ (link a ha l u) (link b hb g v)
  exact ne (congrArg Prod.fst (h.elim (fun e => e.2) (fun e => e.2.trans e.1)))

theorem even_upper (hr : 1 ≤ r) (l : ∀ i, ¬ G i i) (t : P.Full r)
    (two : ¬ FewEdges (range P.q) G) (hk : 1 ≤ k) :
    ∃ N, Start P.vertices (P.Edge G) k N ∧
      (N:ℝ) ≤ (16*(r:ℝ)+19)*(k:ℝ)^(1+1/(2*(r:ℝ)+2)) :=
  Spectrum.upper hr (P.loop l) (deep_conflict hr t two) hk

/-- No hypothesis on the number of arms of length r in the lower bound. -/
theorem even_lower (hr : 1 ≤ r) (s : ∀ i j, G i j → G j i) (l : ∀ i, ¬ G i i)
    (tree : Forest (range P.q) G) (short : P.Bounded r) :
    ∃ D : ℕ, 0 < D ∧ ∀ᶠ k : ℕ in atTop, ∃ n : ℕ, (k:ℝ)^(1+1/(2*(r:ℝ)+2))/D ≤ n ∧
      ∃ e : Fin k → ℕ, (∑ i,e i) = n.choose 2 ∧
        (∃ c : Fin n → Fin n → Fin k, Matches e c) ∧
        ∀ c : Fin n → Fin n → Fin k, Matches e c → Graph.Copy c P.vertices (P.Edge G) := by
  let h := 2*P.q+3
  obtain ⟨D,p,ev⟩ := EvenScale.force hr (budget r P.q P.m) (h*(5*h))
  refine ⟨D,p,?_⟩
  filter_upwards [ev] with k z
  obtain ⟨n,b,e,v,can,all⟩ := z
  refine ⟨n,b,e,v,can,?_⟩
  intro c matchc
  obtain ⟨u,cap,many⟩ := all c matchc
  exact P.join matchc.1 short (forestCopy s l tree cap (subset_univ _) (h:=h)
    (by unfold h;omega) (by rw [card_range];unfold h;omega) many)

theorem forest (hr : 1 ≤ r) (s : ∀ i j, G i j → G j i) (l : ∀ i, ¬ G i i)
    (tree : Forest (range P.q) G) (short : P.Bounded r)
    (hit : ¬ FewEdges (deepSet P.vertices (P.Edge G) (r-1)) (P.Edge G)) :
    EvenLaw P.vertices (P.Edge G) r := by
  obtain ⟨D,p,ev⟩ := even_lower hr s l tree short
  refine ⟨D,p,?_⟩
  filter_upwards [ev,eventually_ge_atTop 1] with k z hk
  obtain ⟨n,b,e,v,_,all⟩ := z
  obtain ⟨N,u,hi⟩ := Spectrum.upper hr (P.loop l) hit hk
  have low : n < N := by
    by_contra! ge
    obtain ⟨c,sc,eq,free⟩ := u.1 n ge e v
    exact free (all c ⟨sc,eq⟩)
  exact ⟨N,u,b.trans_lt (Nat.cast_lt.mpr low),hi⟩

theorem even (hr : 1 ≤ r) (s : ∀ i j, G i j → G j i) (l : ∀ i, ¬ G i i)
    (tree : Forest (range P.q) G) (short : P.Bounded r) (t : P.Full r)
    (two : ¬ FewEdges (range P.q) G) :
    EvenLaw P.vertices (P.Edge G) r :=
  forest hr s l tree short (deep_conflict hr t two)

lemma chooseRoots {V : Type*} {S : Finset V} {q : ℕ} (big : q < S.card) :
    ∃ f : ℕ → V, (∀ i ∈ range q, f i ∈ S) ∧ Set.InjOn f ↑(range q) := by
  classical
  let e := Fintype.equivFinOfCardEq (α:=↥S) (Fintype.card_coe S)
  let ix := fun i : ℕ => (⟨i%S.card,Nat.mod_lt _ (by omega)⟩ : Fin S.card)
  refine ⟨fun i => (e.symm (ix i)).val,fun _ _ => Subtype.property _,?_⟩
  intro i hi j hj eq
  have same := congrArg Fin.val (e.symm.injective (show e.symm (ix i) = e.symm (ix j)
    from Subtype.ext eq))
  exact (Nat.mod_eq_of_lt ((mem_range.mp hi).trans big)).symm.trans
    (same.trans (Nat.mod_eq_of_lt ((mem_range.mp hj).trans big)))

/-- One base edge can be reserved before growing any arms. -/
theorem odd (hr : 2 ≤ r) (l : ∀ i, ¬ G i i) (short : P.Bounded r)
    (t : P.Twin r i) (few : FewEdges (range P.q) G) :
    Law P.vertices (P.Edge G) r := by
  let L := budget r P.q P.m
  apply transfer hr (fun hk => PruneRank.upper hr (P.loop l) (odd_conflict hr t) hk) L
  intro n k c sc rich
  have ql : P.q ≤ L := by unfold L budget;omega
  have le : L ≤ reserve r L := by
    unfold reserve
    linarith only [Nat.zero_le (r*L),Nat.zero_le L,Nat.zero_le r]
  let S := EvenScale.centres c univ r L
  have big : P.q < S.card := by
    by_contra! h
    obtain ⟨v,hv,g⟩ := rich.1 S (h.trans (ql.trans le))
    exact (mem_sdiff.mp hv).2 (EvenScale.mem_centres.mpr
      ⟨mem_univ _,EvenScale.enlargeSupply (reduceBudget g le) sdiff_subset⟩)
  obtain ⟨f,loc,inj⟩ := chooseRoots big
  exact P.join sc short ⟨f,loc,inj,fun x a y b e u d v z g _ => few x a y b e u d v z g⟩

/-- Uniform-depth classification, including disconnected and cyclic bases. -/
theorem trichotomy (hr : 2 ≤ r) (s : ∀ i j, G i j → G j i) (l : ∀ i, ¬ G i i)
    (ne : 1 ≤ P.q) (short : P.Bounded r) (full : P.Full r) :
    (¬ Forest (range P.q) G → Linear P.vertices (P.Edge G)) ∧
    (FewEdges (range P.q) G → Law P.vertices (P.Edge G) r) ∧
    (Forest (range P.q) G → ¬ FewEdges (range P.q) G → EvenLaw P.vertices (P.Edge G) r) :=
  ⟨cyclic (by omega : 1 ≤ r) full l,odd hr l short (full 0 ne),
    fun tree => even (by omega : 1 ≤ r) s l tree short full⟩

end Profile
end Rainbow.Spectrum
