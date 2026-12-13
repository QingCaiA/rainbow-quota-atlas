import Rainbow.Pack96
import Rainbow.Target96
import Rainbow.Abundance96

/-! Disjointness is global even for disconnected bases. -/

open Finset
namespace Rainbow.Spectrum.Profile
open Ranks Ranks.EvenScale ChainRate
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S : Finset V} {c : V → V → C} {P : Profile} {G : ℕ → ℕ → Prop}
  {r : ℕ}

lemma member {a x : ℕ} (h : (a,x) ∈ P.vertices) :
    (x=0 ∧ a < P.q) ∨ (x≠0 ∧ a < P.m ∧ x ≤ 2*P.len a) := by
  rcases mem_union.mp h with b|t
  · obtain ⟨i,hi,e⟩ := mem_image.mp b
    simp only [base,Prod.mk.injEq] at e
    exact .inl ⟨e.2.symm,e.1 ▸ mem_range.mp hi⟩
  obtain ⟨i,hi,e⟩ := mem_biUnion.mp t
  obtain ⟨j,hj,eq⟩ := mem_image.mp e
  by_cases zero : j=0
  · simp [zero,atArm,base] at eq
    exact .inl ⟨eq.2.symm,eq.1 ▸ P.valid i (mem_range.mp hi)⟩
  simp only [atArm,if_neg zero,Prod.mk.injEq] at eq
  obtain ⟨rfl,rfl⟩ := eq
  exact .inr ⟨zero,mem_range.mp hi,Nat.le_of_lt_succ (mem_range.mp hj)⟩

set_option maxHeartbeats 1600000 in
theorem join (sc : ∀ u v, c u v = c v u) (bounded : P.Bounded r)
    (fit : OnSet c (EvenScale.centres c S r (budget r P.q P.m)) (range P.q) G) :
    Graph.Copy c P.vertices (P.Edge G) := by
  obtain ⟨f,loc,inj,rain⟩ := fit
  let A := (range P.q).image f
  let B := (A ×ˢ A).image fun p => c p.1 p.2
  have mem (i) (hi : i < P.q) : f i ∈ A := mem_image_of_mem _ (mem_range.mpr hi)
  have use (i j) (hi : i < P.q) (hj : j < P.q) : c (f i) (f j) ∈ B :=
    mem_image.mpr ⟨(f i,f j),mem_product.mpr ⟨mem i hi,mem j hj⟩,rfl⟩
  have small : A.card ≤ P.q := card_image_le.trans (card_range _).le
  have cost : B.card ≤ P.q*P.q := card_image_le.trans
    ((card_product _ _).le.trans (Nat.mul_le_mul small small))
  obtain ⟨T,Q,clear,runs,vs,cs⟩ := pack (A:=A) (B:=B) (m:=P.m)
    (root:=fun i => f (P.parent i))
    (fun i hi => mem _ (P.valid i hi))
    (fun i hi => (mem_centres.mp (loc _ (mem_range.mpr (P.valid i hi)))).2)
    (by unfold budget;omega)
  have labels (a) : ∃ g, a < P.m → Arm c g (f (P.parent a)) (P.len a) (T a) (Q a) := by
    by_cases h : a < P.m
    · obtain ⟨_,_,u,e⟩ := runs a h
      obtain ⟨g,good⟩ := lab sc u (bounded a h)
      exact ⟨g,fun _ => by rw [e];exact good⟩
    exact ⟨f,fun e => (h e).elim⟩
  choose g good using labels
  let F := fun u : ℕ × ℕ => if u.2=0 then f u.1 else g u.1 u.2
  have baseF (i) : F (base i) = f i := by simp [F,base]
  have armF (a) (ha : a < P.m) (x) : F (P.atArm a x) = g a x := by
    by_cases h : x=0
    · simp [h,atArm,baseF,(good a ha).1]
    simp [atArm,h,F]
  have inside (a x) (h : x≠0 ∧ a < P.m ∧ x ≤ 2*P.len a) : F (a,x) ∈ T a := by
    simpa [F,h.1] using (good a h.2.1).2.1 x h.2.2 h.1
  refine ⟨F,?_,?_⟩
  · rintro ⟨i,x⟩ hi ⟨j,y⟩ hj e
    rcases member hi with ⟨rfl,h⟩|h <;> rcases member hj with ⟨rfl,k⟩|k
    · have t : f i = f j := e
      exact Prod.ext (inj (mem_range.mpr h) (mem_range.mpr k) t) rfl
    · exact (disjoint_left.mp (clear j k.2.1).1 (inside _ _ k)
        (show F (j,y) ∈ A by rw [← e];exact mem i h)).elim
    · exact (disjoint_left.mp (clear i h.2.1).1 (inside _ _ h)
        (show F (i,x) ∈ A by rw [e];exact mem j k)).elim
    have ij : i=j := by
      by_contra ne
      exact disjoint_left.mp (vs i h.2.1 j k.2.1 ne) (inside _ _ h) (e.symm ▸ inside _ _ k)
    subst j
    simp only [F,if_neg h.1,if_neg k.1] at e
    exact Prod.ext rfl ((good i h.2.1).2.2.1 x h.2.2 y k.2.2 e)
  intro u _ v _ a w _ z _ b e
  rcases a with ⟨i,hi,j,hj,d,rfl,rfl⟩|⟨i,hi,x,y,d,rfl,rfl⟩ <;>
    rcases b with ⟨s,hs,t,ht,l,rfl,rfl⟩|⟨s,hs,p,q,l,rfl,rfl⟩
  · simp only [baseF] at e
    rcases rain _ (mem_range.mpr hi) _ (mem_range.mpr hj) d
      _ (mem_range.mpr hs) _ (mem_range.mpr ht) l e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
  · rw [baseF,baseF,armF s hs,armF s hs] at e
    exact (disjoint_left.mp (clear s hs).2 ((good s hs).2.2.2.1 _ _ l)
      (e ▸ use i j hi hj)).elim
  · rw [baseF,baseF,armF i hi,armF i hi] at e
    exact (disjoint_left.mp (clear i hi).2 ((good i hi).2.2.2.1 _ _ d)
      (e.symm ▸ use s t hs ht)).elim
  rw [armF i hi,armF i hi,armF s hs,armF s hs] at e
  have eq : i=s := by
    by_contra ne
    exact disjoint_left.mp (cs i hi s hs ne) ((good i hi).2.2.2.1 _ _ d)
      (e.symm ▸ (good s hs).2.2.2.1 _ _ l)
  subst s
  rcases (good i hi).2.2.2.2 _ _ d _ _ l e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp

end Rainbow.Spectrum.Profile
