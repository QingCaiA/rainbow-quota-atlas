import Rainbow.Alternative106
import Rainbow.Exponent100

/-! Route the ordinary paths first. Nonterminals are allowed to carry
zero-length arms only. The abundant case uses the entire forest. -/
open Finset Filter
namespace Rainbow.Crossing
open Ranks Spectrum Profile Substitution
open Ranks.EvenScale (centres mem_centres)
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
    {S T : Finset V} {c : V → V → C}
    {r x L h j i R q : ℕ} {D : Finset ℕ} {G : ℕ → ℕ → Prop} {P : Profile}

def Marked (P : Profile) (D : Finset ℕ) :=
  ∀ a < P.m, 0 < P.len a → P.parent a ∈ D

noncomputable def heightAt (D : Finset ℕ) (r i : ℕ) := if i ∈ D then r else 0

lemma emptyRoot {v : V} (hv : v ∈ S) : v ∈ EvenScale.centres c S 0 L := by
  refine mem_centres.mpr ⟨hv,?_⟩
  intro U F _ _ clear
  exact ⟨v,_,_,Long.Run.nil hv,by simp [clear],disjoint_empty_left _⟩

lemma decorate (sym : ∀ u v, c u v = c v u)
    (marked : Marked P D) (short : P.Bounded r)
    {g : ℕ → V} (fit : Maps c S G (range P.q) g)
    (rich : ∀ i ∈ D, g i ∈ EvenScale.centres c S r (budget r P.q P.m)) :
    Graph.Copy c P.vertices (P.Edge G) := by
  apply Substitution.attach (r:=r) (d:=heightAt D r) sym
  · intro a ha
    by_cases e : 0 < P.len a
    · rw [heightAt,if_pos (marked _ ha e)];exact short _ ha
    unfold heightAt;split <;> omega
  · intro i _;unfold heightAt; split <;> omega
  refine ⟨g,?_,fit.2⟩
  intro i hi
  by_cases a : i ∈ D
  · rw [heightAt,if_pos a];exact rich i a
  rw [heightAt,if_neg a];exact emptyRoot (fit.1 _ hi)

theorem network {m : ℕ} (sym : ∀ u v, c u v = c v u)
    (marked : Marked P D) (short : P.Bounded r)
    (plan : Plan D G m (range P.q)) (few : FewEdges D G)
    (space : P.q*P.q+P.q ≤ h)
    (ts : T ⊆ EvenScale.centres c S r (budget r P.q P.m)) (big : P.q < T.card)
    (can : ∀ v ∈ T, ∀ w ∈ T, v ≠ w → Channel c S m h v w) :
    Graph.Copy c P.vertices (P.Edge G) := by
  obtain ⟨f,loc,inj⟩ := chooseRoots big
  have atD (i) (hi : i ∈ D) := loc i (plan.sub hi)
  have base : Maps c S G D f :=
    ⟨fun i hi => (mem_centres.mp (ts (atD _ hi))).1,
      fun _ a _ b => inj (plan.sub a) (plan.sub b),
      fun _ a _ b e _ u _ v g _ => few _ a _ b e _ u _ v g⟩
  have ok (i) (hi : i ∈ D) (j) (hj : j ∈ D) (ne : i ≠ j) :=
    can _ (atD i hi) _ (atD j hj) (fun e => ne (base.2.1 hi hj e))
  obtain ⟨g,fit,same⟩ := route sym base ok plan (card_range P.q).le space
  exact decorate sym marked short fit (fun i hi => by rw [same i hi];exact ts (atD _ hi))

noncomputable def room (q : ℕ) := q*q+2*q+3
noncomputable def count (q : ℕ) := room q*(5*room q)+q+1

lemma scale_le (hr : 2 ≤ r) (px : 1 ≤ x) : Substitution.scale r x ≤ bulk r x :=
  Nat.pow_le_pow_right px (by omega)

theorem escape (hr : 2 ≤ r) (px : 1 ≤ x)
    (marked : Marked P D) (short : P.Bounded r)
    (plan : Routes D G (range P.q)) (few : FewEdges D G)
    (force : Package c S r x (budget r P.q P.m) (room P.q) (count P.q))
    (avoid : ¬ Graph.Copy c P.vertices (P.Edge G)) :
    count P.q*bulk r x < (EvenScale.centres c S r (budget r P.q P.m)).card := by
  have z := force.2 0 (by omega)
  rw [Nat.sub_zero] at z
  rcases z with big|⟨Y,sub,bd,can⟩
  · exact big
  have small : P.q ≤ count P.q := by unfold count;omega
  have pos : 0 < quota r x 0 := by unfold quota;positivity
  exact (avoid (network force.1.sym marked short plan few (by unfold room;omega) sub
    ((small.trans (Nat.le_mul_of_pos_right _ pos)).trans_lt bd) can)).elim

theorem realize (hr : 2 ≤ r) (px : 1 ≤ x)
    (s : ∀ i j, G i j → G j i) (l : ∀ i, ¬ G i i)
    (tree : Forest (range P.q) G)
    (marked : Marked P D) (short : P.Bounded r)
    (plan : Routes D G (range P.q)) (few : FewEdges D G)
    (force : Package c S r x (budget r P.q P.m) (room P.q) (count P.q)) :
    Graph.Copy c P.vertices (P.Edge G) := by
  by_contra avoid
  have big := escape hr px marked short plan few force avoid
  let T := EvenScale.centres c S r (budget r P.q P.m)
  have sub : T ⊆ S := fun _ e => (mem_centres.mp e).1
  have bound : (room P.q*(5*room P.q))*Substitution.scale r x < T.card :=
    lt_of_le_of_lt (Nat.mul_le_mul (by unfold count;omega) (scale_le hr px)) big
  exact avoid (P.join force.1.sym short (forestCopy s l tree force.1 sub (h:=room P.q)
    (by unfold room;omega) (by rw [card_range];unfold room;omega) bound))

theorem freeLaw (hr : 2 ≤ r)
    (s : ∀ i j, G i j → G j i) (l : ∀ i, ¬ G i i)
    (tree : Forest (range P.q) G)
    (marked : Marked P D) (short : P.Bounded r) (top : P.Twin r i)
    (plan : Routes D G (range P.q)) (few : FewEdges D G) :
    Exact P.vertices (P.Edge G) (2*r+1) := by
  have up {k} (hk : 1 ≤ k) := PruneRank.upper hr (P.loop l) (odd_conflict hr top) hk
  apply exactOf (C:=16*(r:ℝ)+11) (by positivity)
  · intro k hk
    obtain ⟨N,t,_⟩ := up hk
    exact ⟨N,t⟩
  obtain ⟨M,mp,ev⟩ := Crossing.simultaneous hr (h:=room P.q) (by unfold room;omega)
    (budget r P.q P.m) (count P.q)
  refine ⟨M,mp,?_⟩
  filter_upwards [ev,eventually_ge_atTop 1] with k z hk
  obtain ⟨x,px,b,e,sum,_,all⟩ := z
  obtain ⟨N,t,u⟩ := up hk
  have low : size r x < N := by
    by_contra! ge
    obtain ⟨c,sc,eq,avoid⟩ := t.1 _ ge e sum
    exact avoid (realize hr px s l tree marked short plan few (all c ⟨sc,eq⟩))
  refine ⟨N,t,?_⟩
  simpa only [power,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using
    And.intro (b.trans_lt (Nat.cast_lt.mpr low)) u

theorem classify (hr : 2 ≤ r)
    (s : ∀ i j, G i j → G j i) (l : ∀ i, ¬ G i i)
    (tree : Forest (range P.q) G)
    (marked : Marked P D) (short : P.Bounded r) (top : P.Twin r i)
    (plan : Routes D G (range P.q)) (full : ∀ a ∈ D, P.Twin r a) :
    (FewEdges D G → Exact P.vertices (P.Edge G) (2*r+1)) ∧
    (¬ FewEdges D G → Exact P.vertices (P.Edge G) (2*r+2)) := by
  refine ⟨freeLaw hr s l tree marked short top plan,fun two => ?_⟩
  apply evenExact (by omega : 1 ≤ r) s l tree short
  apply blockade (by omega : 1 ≤ r) plan.sub _ two
  intro a ha
  obtain ⟨u,b,v,d,ne,p,f,t,g⟩ := full a ha
  exact ⟨⟨u,b,v,d,ne,p,f,by omega,by omega⟩,.inl (full a ha)⟩

end Rainbow.Crossing
