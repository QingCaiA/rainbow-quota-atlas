import Rainbow.Geometry106
import Rainbow.Barrier106

/-! Mark the short arc of a cycle. At a marked site attach two arms,
each rooted at that site. The two depths may be different. -/
open Finset Filter
namespace Rainbow.Crossing
open Spectrum Profile Substitution
variable {n t r s i : ℕ}

noncomputable def lengths (n r s i : ℕ) := if i=0 then r else if n ≤ i then s else 0

noncomputable def ring (n t r s : ℕ) : Profile :=
  ⟨n+t+1,2*(n+t+1),fun a => a/2,fun a => lengths n r s (a/2),
    by intro a ha;change a/2<n+t+1;omega⟩

lemma twinsAt (hi : i < n+t+1) (r s) :
    (ring n t r s).Twin (lengths n r s i) i := by
  refine ⟨2*i,show 2*i < 2*(n+t+1) by omega,2*i+1,show 2*i+1 < 2*(n+t+1) by omega,by omega,
    show 2*i/2=i by omega,show (2*i+1)/2=i by omega,?_,?_⟩ <;>
    simp only [ring,show 2*i/2=i by omega,show (2*i+1)/2=i by omega,le_refl]

lemma markedRing (n t r s) : Marked (ring n t r s) (terminals n t) := by
  intro a ha pos
  simp only [terminal,ring,lengths] at *
  split_ifs at pos <;> omega

lemma boundedRing (n t) (le : s ≤ r) : (ring n t r s).Bounded r := by
  intro a _
  simp only [ring,lengths]
  split_ifs <;> omega

lemma topRing (n t r s) : (ring n t r s).Twin r 0 := by
  simpa only [lengths,if_pos rfl] using twinsAt (show 0 < n+t+1 by omega) r s

def Class (n t r s d : ℕ) :=
  Exact (ring n t r s).vertices ((ring n t r s).Edge (arc (n+t))) d

theorem unequalRing (hn : 5 ≤ n) (hr : 2 ≤ r) (le : s ≤ r) :
    Class n 0 r s (2*r+1) :=
  longLaw hr (arcLoop (by omega : 1 ≤ n+0)) (markedRing _ _ _ _) (boundedRing _ _ le) (topRing n 0 r s)
    (ringPlan hn 0) (directFew hn)

theorem extraSite (hn : 5 ≤ n) (ht : 1 ≤ t) (hr : 2 ≤ r) :
    Class n t r r (2*r+2) := by
  have full (a) (ha : a ∈ terminals n t) : (ring n t r r).Twin r a := by
    have z := terminal.mp ha
    have e : lengths n r r a=r := by unfold lengths;split_ifs <;> omega
    simpa only [e] using twinsAt (show a < n+t+1 by omega) r r
  exact (Crossing.trichotomy hr (arcSym _) (arcLoop (by omega : 1 ≤ n+t)) (markedRing _ _ _ _)
    (boundedRing n t (le_refl r)) (ringPlan hn t) ⟨0,terminal.mpr (.inl rfl)⟩ full).2.2
      (directTree hn t) (directMany hn ht)

theorem shape (hn : 5 ≤ n) (t r s) :
    Graph.Connected ((ring n t r s).Edge (arc (n+t))) (ring n t r s).vertices ∧
    Two (ring n t r s).vertices ((ring n t r s).Edge (arc (n+t))) ∧
    ¬ Forest (range (ring n t r s).q) (arc (n+t)) :=
  ⟨Crossing.connected (show 1 ≤ n+t+1 by omega) _,Crossing.two (by omega) rfl,notForest (by omega)⟩

theorem input (hr : 2 ≤ r) :
    Exact (exampleGraph 1 r).vertices ((exampleGraph 1 r).Edge line) (2*r+1) := by
  refine longLaw hr line_loop (D:=range 1) ?_ (example_bounded 1 r) (example_full 1 r 0 (show 0 < 1 by decide))
    Plan.start ?_
  · intro a ha _
    exact mem_range.mpr ((exampleGraph 1 r).valid _ ha)
  simp only [FewEdges,mem_range,line];intros;omega

noncomputable def threshold (n t r s k : ℕ) :=
  Ranks.start (ring n t r s).vertices ((ring n t r s).Edge (arc (n+t))) k

theorem operation (hn : 5 ≤ n) (hr : 2 ≤ r) (hs : 2 ≤ s) (le : s ≤ r) :
    Exact (exampleGraph 1 r).vertices ((exampleGraph 1 r).Edge line) (2*r+1) ∧
    Exact (exampleGraph 1 s).vertices ((exampleGraph 1 s).Edge line) (2*s+1) ∧
    Class n 0 r s (2*r+1) ∧
    ¬ HasPower (ring n 0 r s).vertices ((ring n 0 r s).Edge (arc (n+0))) ((13:ℝ)/11) := by
  refine ⟨input hr,input hs,unequalRing hn hr le,?_⟩
  exact (unequal hr (arcLoop (by omega : 1 ≤ n+0)) (markedRing _ _ _ _) (boundedRing n 0 le)
    (topRing n 0 r s) (ringPlan hn 0) (directFew hn)).test

theorem sameCycle (hn : 5 ≤ n) (hr : 2 ≤ r) :
    Class (n+1) 0 r r (2*r+1) ∧ Class n 1 r r (2*r+2) ∧
    Tendsto (fun k => (threshold n 1 r r k:ℝ)/threshold (n+1) 0 r r k) atTop (nhds 0) := by
  have a := unequalRing (by omega : 5 ≤ n+1) hr (le_refl r)
  have b := extraSite hn (by decide : 1 ≤ 1) hr
  unfold Class at a b
  exact ⟨a,b,a.ratio b (by omega) (by omega)⟩

end Rainbow.Crossing
