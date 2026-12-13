import Rainbow.Odd106
import Rainbow.Even106

open Finset Filter
namespace Rainbow.Crossing
open Ranks Spectrum Profile Substitution PruneRank
open Ranks.EvenScale (centres mem_centres)
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
    {S : Finset V} {c : V → V → C}
    {r x i k b : ℕ} {D : Finset ℕ} {G : ℕ → ℕ → Prop} {P : Profile}

theorem realizeLong (s : ∀ i j, G i j → G j i) (l : ∀ i, ¬ G i i)
    (tree : Forest D G)
    (marked : Marked P D) (short : P.Bounded r)
    (plan : Plan D G 5 (range P.q))
    (cap : Caps c S ∅ b (b^2))
    (pool : Pool c S (EvenScale.centres c S r (budget r P.q P.m)) (room P.q) (count P.q*b)) :
    Graph.Copy c P.vertices (P.Edge G) := by
  obtain ⟨Y,t,big,can⟩ := pool
  have card := (card_le_card plan.sub).trans (card_range P.q).le
  have low : room P.q*(5*room P.q)*b < Y.card :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (by unfold count;omega)) big
  have ys : Y ⊆ S := fun _ a => (mem_centres.mp (t a)).1
  obtain ⟨f,loc,inj,rain⟩ := forestCopy s l tree cap ys (h:=room P.q) (by unfold room;omega)
    (by unfold room;omega) low
  have base : Maps c S G D f := ⟨fun _ a => ys (loc _ a),inj,rain⟩
  have ok (v) (a : v ∈ D) (w) (e : w ∈ D) (ne : v ≠ w) :=
    can _ (loc _ a) _ (loc _ e) (fun q => ne (inj a e q))
  obtain ⟨g,fit,same⟩ := route cap.sym base ok plan (card_range P.q).le (by unfold room;omega)
  exact decorate cap.sym marked short fit (fun i hi => by rw [same i hi];exact t (loc _ hi))

theorem evenLong (hr : 1 ≤ r)
    (s : ∀ i j, G i j → G j i) (l : ∀ i, ¬ G i i)
    (tree : Forest D G)
    (marked : Marked P D) (short : P.Bounded r)
    (plan : Plan D G 5 (range P.q))
    (hit : Substitution.Conflict P.vertices (P.Edge G) r) :
    Exact P.vertices (P.Edge G) (2*r+2) := by
  have up {k} (hk : 1 ≤ k) := Substitution.upper hr (P.loop l) hit hk
  apply exactOf (C:=16*(r:ℝ)+19) (by positivity)
  · intro k hk
    obtain ⟨N,t,_⟩ := up hk
    exact ⟨N,t⟩
  obtain ⟨M,mp,ev⟩ := EvenScale.fiveVector hr (m:=room P.q) (by unfold room;omega)
    (budget r P.q P.m) (count P.q)
  refine ⟨M,mp,?_⟩
  filter_upwards [ev,eventually_ge_atTop 1] with k z hk
  obtain ⟨n,b,e,sum,_,all⟩ := z
  obtain ⟨N,t,u⟩ := up hk
  have low : n < N := by
    by_contra! ge
    obtain ⟨c,sc,eq,avoid⟩ := t.1 _ ge e sum
    obtain ⟨_,cap,pool⟩ := all c ⟨sc,eq⟩
    exact avoid (realizeLong s l tree marked short plan cap pool)
  refine ⟨N,t,?_⟩
  simpa only [power,Spectrum.exponent,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using
    And.intro (b.trans_lt (Nat.cast_lt.mpr low)) u

lemma cyclic (l : ∀ i, ¬ G i i) (sub : D ⊆ range P.q)
    (full : ∀ a ∈ D, P.Twin 1 a) (bad : ¬ Forest D G) :
    Linear P.vertices (P.Edge G) := by
  apply HubCore.linear _ (P.loop l)
  unfold Forest at bad
  push_neg at bad
  obtain ⟨A,incl,ne,large⟩ := bad
  refine ⟨A.image base,ne.image _,?_⟩
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨u,hu,v,hv,e,g,d⟩ := large i hi
  have m (j) (hj : j ∈ A) := mem_range.mp (sub (incl hj))
  exact ⟨(full _ (incl hi)).hub le_rfl,_,mem_image_of_mem base hu,_,mem_image_of_mem base hv,
    fun eq => d (congrArg Prod.fst eq),edge_base (m _ hi) (m _ hu) e,edge_base (m _ hi) (m _ hv) g⟩

theorem trichotomy (hr : 2 ≤ r) (s : ∀ i j, G i j → G j i) (l : ∀ i, ¬ G i i)
    (marked : Marked P D) (short : P.Bounded r)
    (plan : Plan D G 5 (range P.q)) (ne : D.Nonempty) (full : ∀ a ∈ D, P.Twin r a) :
    (¬ Forest D G → Linear P.vertices (P.Edge G)) ∧
    (FewEdges D G → Exact P.vertices (P.Edge G) (2*r+1)) ∧
    (Forest D G → ¬ FewEdges D G → Exact P.vertices (P.Edge G) (2*r+2)) := by
  have one (a) (ha : a ∈ D) : P.Twin 1 a := by
    obtain ⟨u,b,v,d,neq,p,f,t,g⟩ := full a ha
    exact ⟨u,b,v,d,neq,p,f,by omega,by omega⟩
  obtain ⟨i,hi⟩ := ne
  exact ⟨Crossing.cyclic l plan.sub one,longLaw hr l marked short (full _ hi) plan,
    fun tree many => evenLong (by omega : 1 ≤ r) s l tree marked short plan
      (blockade (by omega) plan.sub (fun a ha => ⟨one _ ha,.inl (full a ha)⟩) many)⟩

end Rainbow.Crossing
