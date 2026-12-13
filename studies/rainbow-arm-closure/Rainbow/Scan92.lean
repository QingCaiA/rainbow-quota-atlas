import Rainbow.Sample92

/-!
For each observer add one colour. The unobserved pairs then cost O((σ+1)db), by
applying both coordinate estimates to the same sample.
-/

open Finset
namespace Rainbow.Ranks
open Nested
open Long (Gate)
variable {I V C : Type*} [DecidableEq V] [DecidableEq C]
  {E : Finset I} {x y : I → V} {S T R : Finset V} {B D : Finset C}
  {c : V → V → C} {F : V → Finset C} {r : V → ℕ} {b A d q L t σ : ℕ}
set_option maxHeartbeats 850000 in
lemma scan (H : Caps c S B b A) (a : MapCap E x S d) (g : MapCap E y S d)
    (inj : Set.InjOn (fun i => (x i,y i)) ↑E)
    (edge : ∀ i ∈ E, x i ≠ y i ∧ c (x i) (y i) ∈ B)
    (h : Gate c S r F) (size : ∀ v, (F v).card ≤ σ)
    (ca : Cheap σ c E x y (d*b)) (cg : Cheap σ c E y x (d*b))
    (lim : E.card ≤ 10000000000*(σ+1)*(d*b))
    (u : V) (hu : u ∈ S) (root : ∀ i ∈ E, r u ≤ r (x i)) (row : (nbr c S B u).card ≤ d) :
    ∃ Z : Finset C, F u ⊆ Z ∧ Z.card ≤ σ+1 ∧
      Few E (fun i => u ≠ x i ∧ u ≠ y i ∧ c u (x i) ∉ Z ∧ c u (y i) ∉ Z)
        ((10000000*(σ+1)*(d*b))+(d*b+d*b+σ*(2*A))) := by
  classical
  let T := E.filter fun i => u ≠ x i ∧ u ≠ y i ∧ c u (x i) ∉ F u ∧ c u (y i) ∉ F u ∧ c u (x i) = c u (y i)
  suffices ∃ Z : Finset C, F u ⊆ Z ∧ Z.card ≤ σ+1 ∧
      Few E (fun i => i ∈ T ∧ c u (y i) ∉ Z) (10000000*(σ+1)*(d*b)) by
    obtain ⟨Z,sub,sz,cost⟩ := this
    have guard : Few E (fun i => c (x i) (y i) ∈ F u) (σ*(2*A)) := by
      let G := E.filter fun i => c (x i) (y i) ∈ F u
      refine ⟨G,?_,fun i e z => mem_filter.mpr ⟨e,z⟩⟩
      apply le_trans _ ((mass_bound c S (F u) A (fun i _ => H.all i)).trans
        (Nat.mul_le_mul_right _ (size u)))
      exact card_le_card_of_injOn (fun i => (x i,y i)) (fun i ei => by
        obtain ⟨m,z⟩ := mem_filter.mp ei
        exact mem_pairs.mpr ⟨a.sub i m,g.sub i m,(edge i m).1,z⟩) (inj.mono (filter_subset _ _))
    refine ⟨Z,sub,sz,?_⟩
    have rev := repeatCost H g a (fun _ h1 _ h2 e => inj h1 h2 (congrArg Prod.swap e)) u hu row
    apply (cost.add (((repeatCost H a g inj u hu row).add rev).add guard)).imp
    rintro i hi ⟨ux,uy,nx,ny⟩
    obtain ⟨ne,l⟩ := edge i hi
    have dx : c u (x i) ∉ F u := fun e => nx (sub e)
    have dy : c u (y i) ∉ F u := fun e => ny (sub e)
    by_cases f : c u (x i) = c (x i) (y i)
    · exact .inr (.inl (.inl ⟨ux,ne,f.symm ▸ l,f.symm⟩))
    by_cases z : c u (y i) = c (x i) (y i)
    · exact .inr (.inl (.inr ⟨uy,ne.symm,z.symm ▸ l,(H.sym ..).trans z.symm⟩))
    by_cases hit : c (x i) (y i) ∈ F u
    · exact .inr (.inr hit)
    exact .inl ⟨mem_filter.mpr ⟨hi,ux,uy,dx,dy,h.eq hu (a.sub _ hi) (g.sub _ hi)
      (root i hi) dx dy hit ux uy ne f z⟩,ny⟩
  by_cases small : T.card ≤ (10000000*(σ+1)*(d*b))
  · exact ⟨F u,Subset.rfl,(size u).trans (Nat.le_succ _),T,small,fun _ _ hp => hp.1⟩
  have t : T ⊆ E := filter_subset _ _
  let D := fun v => insert (c u v) (F u)
  have fs (v) : (D v).card ≤ σ+1 := (card_insert_le ..).trans (Nat.add_le_add_right (size u) _)
  have lt := a.rest t
  have rt := g.rest t
  have diag : Few (T ×ˢ T) (fun z => x z.1 = y z.2) (T.card*d) :=
    rows fun i _ => ⟨_,rt.cap (x i),fun _ m e => mem_filter.mpr ⟨m,e.symm⟩⟩
  have cost := diag.add (((cg.rest t) D fs).add ((ca.rest t) D fs).swap)
  have cut : T.card*d + (10000000000000*(σ+1)^2*(d*b)^2+10000000000000*(σ+1)^2*(d*b)^2) ≤ (10000000*(σ+1)*(d*b))*(10000000*(σ+1)*(d*b)) := by
    linarith only [Nat.mul_le_mul_right d ((card_le_card t).trans lim),
      Nat.mul_le_mul_left ((σ+1)*d*d*b) H.pos,
      Nat.zero_le ((d*b)^2),Nat.zero_le (σ*(d*b)^2),Nat.zero_le (σ^2*(d*b)^2)]
  obtain ⟨i,hi,cheap⟩ := byRow (cost.weaken cut) (lt_of_not_ge small)
  refine ⟨D (x i),subset_insert ..,fs _,?_⟩
  obtain ⟨W,w,cover⟩ := cheap
  refine ⟨W,w,?_⟩
  rintro j _ ⟨tj,out⟩
  apply cover j tj
  obtain ⟨ei,ux,_,nx,_,ex⟩ := mem_filter.mp hi
  obtain ⟨ej,_,uy,_,ny,ey⟩ := mem_filter.mp tj
  by_cases xy : x i=y j
  · exact .inl xy
  by_cases l : c (x i) (y j) ∈ D (y i)
  · exact .inr (.inl ⟨xy,l⟩)
  by_cases r : c (y j) (x i) ∈ D (x j)
  · exact .inr (.inr ⟨Ne.symm xy,r⟩)
  have f : c u (x i) ≠ c (x i) (y j) := fun eq => l (mem_insert.mpr (.inl (eq.symm.trans ex)))
  have f' : c u (y j) ≠ c (x i) (y j) := fun eq => r (mem_insert.mpr (.inl
    ((H.sym ..).trans (eq.symm.trans ey.symm))))
  exact (out (mem_insert.mpr (.inl (h.eq hu (a.sub _ ei) (g.sub _ ej) (root i ei)
    nx ny (fun k => l (mem_insert_of_mem k)) ux uy xy f f').symm))).elim

end Rainbow.Ranks
