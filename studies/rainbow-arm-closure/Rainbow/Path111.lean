import Rainbow.Handle111

/-! Two private arms at each site. At a terminal they constitute just
ONE rooted chain. The intermediate sites carry two single triangles. -/
open Finset Filter
namespace Rainbow.ArmClosure
open Spectrum Profile Ranks ChainRate
open Substitution (EndPoint Exact power HasPower)
variable {q r t i s : ℕ}

noncomputable def path (q r t : ℕ) : Profile :=
  ⟨q,2*q,fun a => a/2,fun a =>
    if EndPoint q (a/2) then (if a%2=0 then r else t) else 1,
    by intro a h;change a/2 < q;omega⟩

lemma atSite (_hi : i < q) (r t) :
    (path q r t).len (2*i) = (if EndPoint q i then r else 1) ∧
    (path q r t).len (2*i+1) = (if EndPoint q i then t else 1) := by
  simp only [path,show 2*i/2=i by omega,show (2*i+1)/2=i by omega,
    if_pos (show 2*i%2=0 by omega),if_neg (show ¬(2*i+1)%2=0 by omega),and_self]

lemma pathFull (q) (hr : 1 ≤ r) (ht : 1 ≤ t) : (path q r t).Full 1 := by
  intro i hi
  change i < q at hi
  have g := atSite hi r t
  refine ⟨2*i,show 2*i < 2*q by omega,2*i+1,show 2*i+1 < 2*q by omega,
    by omega,show 2*i/2=i by omega,show (2*i+1)/2=i by omega,?_,?_⟩
  · rw [g.1];split <;> omega
  rw [g.2];split <;> omega

lemma singleMax (q) (hr : 2 ≤ r) (lt : t < r) (i) : ¬(path q r t).Twin r i := by
  simp only [Twin,path]
  rintro ⟨a,_,b,_,ne,pa,pb,p,q⟩
  split_ifs at p q <;> omega

lemma pathReady (hq : 2 ≤ q) (hr : 2 ≤ r) (ht : 1 ≤ t) :
    Ready (path q r t) line (range q) r := by
  refine ⟨?_,fun no => (no 0 (mem_range.mpr (by omega)) 1 (mem_range.mpr hq) (.inl rfl)).elim⟩
  intro i hi
  have m := mem_range.mp hi
  refine ⟨pathFull q (by omega : 1 ≤ r) ht i m,?_⟩
  by_cases h : EndPoint q i
  · refine .inl ⟨2*i,show 2*i < 2*q by omega,show 2*i/2=i by omega,?_⟩
    rw [(atSite m r t).1,if_pos h]
  unfold EndPoint at h
  exact .inr ⟨i-1,mem_range.mpr (by omega),i+1,mem_range.mpr (by omega),by omega,.inr (by omega),.inl rfl⟩

def PathRate (q r t d : ℕ) := Exact (path q r t).vertices ((path q r t).Edge line) d

theorem pathLaw (hq : 2 ≤ q) (hr : 2 ≤ r) (ht : 1 ≤ t) (le : t ≤ r) :
    Graph.Connected ((path q r t).Edge line) (path q r t).vertices ∧
    Two (path q r t).vertices ((path q r t).Edge line) ∧
    PathRate q r t (if q=2 then 2*r+1 else 2*r+2) := by
  have bound : (path q r t).Bounded r := by
    intro a _
    simp only [path]
    split_ifs <;> omega
  have rule := classify hr line_sym line_loop (netBase _ line bound) (pathReady hq hr ht)
  have ne : 1 ≤ (path q r t).q := show 1 ≤ q by omega
  refine ⟨Profile.connected ne,Profile.two ne le_rfl (pathFull _ (by omega) ht),?_⟩
  split
  next eq => subst q;exact rule.2.1 line_few
  next g =>
    have sub : range 3 ⊆ range q := range_mono (by omega)
    exact rule.2.2 (line_tree q) fun h =>
      line_many fun a ha b hb e v hv w hw => h a (sub ha) b (sub hb) e v (sub hv) w (sub hw)

theorem oneBridge (hr : 2 ≤ r) (ht : 1 ≤ t) (le : t ≤ r) :
    PathRate 2 r t (2*r+1) := (pathLaw (by decide : 2 ≤ 2) hr ht le).2.2

theorem several (hq : 3 ≤ q) (hr : 2 ≤ r) (ht : 1 ≤ t) (le : t ≤ r) :
    PathRate q r t (2*r+2) := by
  simpa only [if_neg (show ¬q=2 by omega)] using (pathLaw (by omega : 2 ≤ q) hr ht le).2.2

noncomputable def value (q r t k : ℕ) := start (path q r t).vertices ((path q r t).Edge line) k

theorem contrast (hq : 3 ≤ q) (hr : 2 ≤ r) (ht : 1 ≤ t) (lt : t < r) :
    (∀ i, ¬(path 2 r t).Twin r i) ∧ (∀ i, ¬(path q r t).Twin r i) ∧
    PathRate 2 r t (2*r+1) ∧ PathRate q r t (2*r+2) ∧
    Tendsto (fun k => (value q r t k:ℝ)/value 2 r t k) atTop (nhds 0) := by
  have u := oneBridge hr ht lt.le
  have v := several hq hr ht lt.le
  exact ⟨singleMax _ hr lt,singleMax _ hr lt,u,v,Exact.ratio u v (by omega) (by omega)⟩

end Rainbow.ArmClosure
