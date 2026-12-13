import Rainbow.Operator111
import Rainbow.Switch111
import Rainbow.Geometry106

open Finset Filter
namespace Rainbow.ArmClosure
open Spectrum Profile Ranks Crossing
open Substitution (Exact)
variable {n t r i : ℕ}

noncomputable def cycle (n t r : ℕ) : Profile :=
  ⟨n+t+1,2*(n+t+1),fun a => a/2,fun a =>
    if a/2 ∈ terminals n t then (if a%2=0 then r else 1) else 0,
    by intro a ha;change a/2 < n+t+1;omega⟩

lemma marked (n t r) : Marked (cycle n t r) (terminals n t) := by
  intro a _ pos
  simp only [cycle] at *
  by_contra no
  simp [no] at pos

lemma cap (n t) (hr : 2 ≤ r) : (cycle n t r).Bounded r := by
  intro a _
  simp only [cycle];split_ifs <;> omega

lemma live (hr : 2 ≤ r) (hi : i ∈ terminals n t) : Active (cycle n t r) r i := by
  have l := terminal.mp hi
  have a : 2*i < 2*(n+t+1) := by omega
  have b : 2*i+1 < 2*(n+t+1) := by omega
  have p : 2*i/2=i := by omega
  have f : (2*i+1)/2=i := by omega
  have u : (cycle n t r).len (2*i)=r := by simp only [cycle,p,if_pos hi,if_pos (show 2*i%2=0 by omega)]
  have v : (cycle n t r).len (2*i+1)=1 := by
    simp only [cycle,f,if_pos hi,if_neg (show ¬(2*i+1)%2=0 by omega)]
  exact ⟨⟨_,a,_,b,by omega,p,f,by omega,v.ge⟩,_,a,p,u.ge⟩

theorem cycleLaw (hn : 5 ≤ n) (hr : 2 ≤ r) (t : ℕ) :
    Graph.Connected ((cycle n t r).Edge (arc (n+t))) (cycle n t r).vertices ∧
    Two (cycle n t r).vertices ((cycle n t r).Edge (arc (n+t))) ∧
    Exact (cycle n t r).vertices ((cycle n t r).Edge (arc (n+t)))
      (if t=0 then 2*r+1 else 2*r+2) := by
  have net : Network (cycle n t r) (arc (n+t)) (terminals n t) r :=
    ⟨marked _ _ _,cap _ _ hr,.inl (ringPlan hn t)⟩
  have ready : Ready (cycle n t r) (arc (n+t)) (terminals n t) r := by
    refine ⟨fun i h => ⟨(live hr h).1,.inl (live hr h).2⟩,?_⟩
    exact fun no => (no 0 (terminal.mpr (.inl rfl)) (n+t) (terminal.mpr (by omega))
      (.inr (.inl ⟨rfl,rfl⟩))).elim
  have rule := ArmClosure.classify hr (arcSym _) (arcLoop (by omega)) net ready
  refine ⟨Crossing.connected (P:=cycle n t r) (show 1 ≤ n+t+1 by omega) _,
    Crossing.two (by omega : 2 ≤ n+t) rfl,?_⟩
  split
  next e => subst t;exact rule.2.1 (directFew hn)
  next e => exact rule.2.2 (directTree hn t) (directMany hn (by omega))

def chord (n i j : ℕ) := arc (n+1) i j ∨ (i=0 ∧ j=n) ∨ (j=0 ∧ i=n)

theorem closedCycle (hn : 5 ≤ n) (hr : 2 ≤ r) :
    LinearAll (cycle n 1 r) (chord n) := by
  have plan : Crossing.Plan (terminals n 1) (chord n) 5 (range (n+1+1)) := by
    have a : Segment (terminals n 1) (terminals n 1) (chord n) id n := by
      refine ⟨by omega,fun _ _ _ _ e => e,terminal.mpr (.inl rfl),
        terminal.mpr (.inr ⟨le_rfl,show n ≤ n+1 by omega⟩),?_,?_⟩
      · intro i hi lo;rw [id_eq,terminal];omega
      rw [span]
      intro i hi j hj e
      simp only [mem_range] at hi hj
      rw [terminal,terminal]
      unfold chord arc line at e
      by_cases k : i < n ∧ i+1=j
      · exact .inr ⟨i,k.1,.inl ⟨rfl,k.2.symm⟩⟩
      by_cases u : j < n ∧ j+1=i
      · exact .inr ⟨j,u.1,.inr ⟨rfl,u.2.symm⟩⟩
      left;omega
    rw [← span]
    exact .add hn .start a
  have net : Network (cycle n 1 r) (chord n) (terminals n 1) r :=
    ⟨marked _ _ _,cap _ _ hr,.inl plan⟩
  apply loopLaw (by omega : 1 ≤ r) (by unfold chord arc line;intro i;omega) net
    (fun _ h => (live hr h).1)
  intro tr
  have z : 0 ∈ terminals n 1 := terminal.mpr (.inl rfl)
  have u : n ∈ terminals n 1 := terminal.mpr (by omega)
  have v : n+1 ∈ terminals n 1 := terminal.mpr (by omega)
  obtain ⟨x,hx,only⟩ := tr _ Subset.rfl ⟨_,z⟩
  have all := terminal.mp hx
  by_cases e : x=0
  · have := only _ u _ v (by unfold chord arc line;omega) (by unfold chord arc line;omega)
    omega
  by_cases e' : x=n
  · have := only _ z _ v (by unfold chord arc line;omega) (by unfold chord arc line;omega)
    omega
  have := only _ z _ u (by unfold chord arc line;omega) (by unfold chord arc line;omega)
  omega

theorem predictions :
    PathRate 2 4 1 9 ∧ (∀ q, 3 ≤ q → PathRate q 4 1 10) ∧ PathRate 5 3 1 8 ∧
    Exact (cycle 5 1 4).vertices ((cycle 5 1 4).Edge (arc 6)) 10 ∧
    LinearAll (cycle 5 1 4) (chord 5) := by
  exact ⟨oneBridge (by decide : 2 ≤ 4) (by decide : 1 ≤ 1) (by decide),
    fun _ q => several q (by decide : 2 ≤ 4) (by decide : 1 ≤ 1) (by decide),
    several (by decide : 3 ≤ 5) (by decide : 2 ≤ 3) (by decide : 1 ≤ 1) (by decide),
    (cycleLaw (by decide : 5 ≤ 5) (by decide : 2 ≤ 4) 1).2.2,
    closedCycle (by decide : 5 ≤ 5) (by decide : 2 ≤ 4)⟩

end Rainbow.ArmClosure
