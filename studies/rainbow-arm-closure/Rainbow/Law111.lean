import Rainbow.Forcing111

open Finset Filter
namespace Rainbow.ArmClosure
open Ranks PruneRank Spectrum Profile Crossing
open Substitution (Exact HasPower Silent power)
variable {P : Profile} {G : ℕ → ℕ → Prop} {r i a b : ℕ} {D E : Finset ℕ}

theorem oddLaw (hr : 2 ≤ r) (s : ∀ i j, G i j → G j i) (l : ∀ i, ¬G i i)
    (net : Network P G D r) (few : FewEdges D G) (hit : Trigger P G r) :
    Exact P.vertices (P.Edge G) (2*r+1) :=
  finish (by positivity) (upperOdd hr s l hit) (forceOdd hr s l net few)

theorem evenLaw (hr : 1 ≤ r) (s : ∀ i j, G i j → G j i) (l : ∀ i, ¬G i i)
    (net : Network P G D r) (tree : Forest D G)
    (hit : Obstruction P.vertices (P.Edge G) (r-1) True) :
    Exact P.vertices (P.Edge G) (2*r+2) :=
  finish (by positivity) (evenUpper hr (P.symm s) (P.loop l) hit) (forceEven hr s l net tree)

theorem backbone (hr : 1 ≤ r) (s : ∀ i j, G i j → G j i) (l : ∀ i, ¬G i i)
    (net : Network P G D r) (tree : Forest D G)
    (sub : E ⊆ D) (ends : Ends P G r E) (many : ¬FewEdges E G) :
    Exact P.vertices (P.Edge G) (2*r+2) :=
  evenLaw hr s l net tree (twoEdges hr s l (sub.trans net.sub)
    (fun T h => tree T (h.trans sub)) ends many)

lemma fewLong (l : ∀ i, ¬G i i) (ends : Ends P G r D)
    (few : FewEdges D G) (hi : i ∈ D) : Active P r i := by
  refine ⟨(ends _ hi).1,(ends _ hi).2.resolve_right ?_⟩
  rintro ⟨y,hy,z,hz,ne,e,g⟩
  rcases few _ hi _ hy e _ hi _ hz g with t|t
  · exact ne t.2
  exact l _ (t.1 ▸ g)

lemma meeting (l : ∀ i, ¬G i i) (sub : D ⊆ range P.q) (ends : Ends P G r D)
    (few : FewEdges D G) (edge : ¬Silent D G) : Link P G r := by
  unfold Silent at edge
  push_neg at edge
  obtain ⟨i,hi,j,hj,e⟩ := edge
  exact ⟨i,mem_range.mp (sub hi),j,mem_range.mp (sub hj),e,
    fewLong l ends few hi,fewLong l ends few hj⟩

def LinearAll (P : Profile) (G : ℕ → ℕ → Prop) :=
  (∀ k, 1 ≤ k → Start P.vertices (P.Edge G) k (start P.vertices (P.Edge G) k)) ∧
  Linear P.vertices (P.Edge G)

theorem loopLaw (_hr : 1 ≤ r) (l : ∀ i, ¬G i i) (net : Network P G D r)
    (hubs : ∀ i ∈ D, P.Twin 1 i) (bad : ¬Forest D G) : LinearAll P G := by
  refine ⟨?_,Crossing.cyclic l net.sub hubs bad⟩
  intro k hk
  have core : HubCore P.vertices (P.Edge G) := by
    unfold Forest at bad
    push_neg at bad
    obtain ⟨A,incl,ne,large⟩ := bad
    refine ⟨A.image base,ne.image _,?_⟩
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨u,hu,v,hv,e,g,d⟩ := large i hi
    have m (j) (hj : j ∈ A) := mem_range.mp (net.sub (incl hj))
    exact ⟨(hubs _ (incl hi)).hub le_rfl,_,mem_image_of_mem base hu,_,mem_image_of_mem base hv,
      fun eq => d (congrArg Prod.fst eq),edge_base (m _ hi) (m _ hu) e,edge_base (m _ hi) (m _ hv) g⟩
  classical
  have ex : ∃ N, Graph.Universal P.vertices (P.Edge G) k N := ⟨_,core.bound (P.loop l) hk⟩
  have z : Start P.vertices (P.Edge G) k (Nat.find ex) := Nat.isLeast_find ex
  rw [z.eq]
  exact z

/-- Isolated sites are allowed. If there are no direct edges,
a separate odd trigger is needed. -/
def Ready (P : Profile) (G : ℕ → ℕ → Prop) (D : Finset ℕ) (r : ℕ) :=
  Ends P G r D ∧ (Silent D G → Trigger P G r)

theorem classify (hr : 2 ≤ r) (s : ∀ i j, G i j → G j i) (l : ∀ i, ¬G i i)
    (net : Network P G D r) (ready : Ready P G D r) :
    (¬Forest D G → LinearAll P G) ∧
    (FewEdges D G → Exact P.vertices (P.Edge G) (2*r+1)) ∧
    (Forest D G → ¬FewEdges D G → Exact P.vertices (P.Edge G) (2*r+2)) := by
  refine ⟨loopLaw (by omega : 1 ≤ r) l net (fun _ h => (ready.1 _ h).1),?_,
    fun tr => backbone (by omega : 1 ≤ r) s l net tr Subset.rfl ready.1⟩
  intro few
  apply oddLaw hr s l net few
  by_cases empty : Silent D G
  · exact ready.2 empty
  exact .inr (.inl (meeting l net.sub ready.1 few empty))

theorem units (hr : 2 ≤ r) (s : ∀ i j, G i j → G j i) (l : ∀ i, ¬G i i)
    (net : Network P G D r) (ready : Ready P G D r) :
    Units P.vertices (P.Edge G) r := by
  have rule := classify hr s l net ready
  intro β hp g
  by_cases forest : Forest D G
  · by_cases few : FewEdges D G
    · exact .inl ((rule.2.1 few).unique.mp g)
    exact .inr ((rule.2.2 forest few).unique.mp g)
  exact (not_lt_of_ge (linearLimit (rule.1 forest).2 g) hp).elim

theorem numerator (hr : 2 ≤ r) (s : ∀ i j, G i j → G j i) (l : ∀ i, ¬G i i)
    (net : Network P G D r) (ready : Ready P G D r)
    (ap : 0 < a) (bp : 0 < b) (cop : Nat.Coprime a b)
    (g : HasPower P.vertices (P.Edge G) (1+(a:ℝ)/b)) :
    a=1 ∧ (b=2*r+1 ∨ b=2*r+2) :=
  (units hr s l net ready).numerator ap bp cop g

end Rainbow.ArmClosure
