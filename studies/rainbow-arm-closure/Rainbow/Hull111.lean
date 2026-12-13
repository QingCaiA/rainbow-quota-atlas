import Rainbow.Law111

/-! Prune vertices not bearing a full arm. The two protected endpoints
need not be the leaves of the original tree. -/
open Finset
namespace Rainbow.ArmClosure
open Spectrum Profile
open Substitution (Exact)
variable {P : Profile} {G : ℕ → ℕ → Prop} {r i j x : ℕ} {T D E : Finset ℕ}

lemma prune (s : ∀ i j, G i j → G j i) (tr : Graph.Connected G T)
    (remain : (T.erase x).Nonempty) (light : ¬ ForkAt G T x) :
    Graph.Connected G (T.erase x) := by
  refine ⟨remain,?_⟩
  intro U sub ne
  have ut : U ⊆ T := sub.1.trans (erase_subset ..)
  obtain ⟨v,hv,out,y,hy,e⟩ := tr.2 U ⟨ut,fun h => sub.2 ((erase_subset ..).trans h)⟩ ne
  by_cases vx : v=x
  · subst v
    have big : insert x U ⊂ T := by
      refine ⟨insert_subset hv ut,fun h => sub.2 ?_⟩
      intro p hp
      exact (mem_insert.mp (h (mem_erase.mp hp).2)).resolve_left (mem_erase.mp hp).1
    obtain ⟨w,hw,n,z,hz,g⟩ := tr.2 _ big (insert_nonempty ..)
    rw [mem_insert,not_or] at n
    rcases mem_insert.mp hz with rfl|h
    · exact (light ⟨_,ut hy,_,hw,fun a => n.2 (a ▸ hy),e,s _ _ g⟩).elim
    exact ⟨w,mem_erase.mpr ⟨n.1,hw⟩,n.2,z,h,g⟩
  exact ⟨v,mem_erase.mpr ⟨vx,hv⟩,out,y,hy,e⟩

theorem hull (s : ∀ i j, G i j → G j i) (tr : Graph.Connected G T)
    (one : ∀ v ∈ T, P.Twin 1 v)
    (hi : i ∈ T) (long : LongAt P r i) :
    ∃ E ⊆ T, Graph.Connected G E ∧ Ends P G r E ∧ ∀ v ∈ T, LongAt P r v → v ∈ E := by
  classical
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases ok : ∀ v ∈ T, LongAt P r v ∨ ForkAt G T v
    · exact ⟨T,Subset.rfl,tr,fun v h => ⟨one _ h,ok v h⟩,fun _ h _ => h⟩
    push_neg at ok
    obtain ⟨x,hx,no,thin⟩ := ok
    have keep (v) (hv : v ∈ T) (a : LongAt P r v) : v ∈ T.erase x :=
      mem_erase.mpr ⟨fun p => no (p ▸ a),hv⟩
    have stay := keep _ hi long
    obtain ⟨E,sub,conn,ends,all⟩ := ih _ (erase_ssubset hx) (prune s tr ⟨_,stay⟩ thin)
      (fun _ h => one _ (mem_erase.mp h).2) stay
    exact ⟨E,sub.trans (erase_subset ..),conn,ends,fun v h a => all _ (keep v h a) a⟩

lemma twoOfApart (tr : Graph.Connected G E) (hi : i ∈ E) (hj : j ∈ E)
    (ne : i ≠ j) (away : ¬G i j) : ¬FewEdges E G := by
  intro few
  have nei (a b) (ha : a ∈ E) (hb : b ∈ E) (dif : a ≠ b) :
      ∃ x ∈ E, x ≠ a ∧ G x a := by
    have sub : ({a} : Finset ℕ) ⊂ E :=
      ⟨singleton_subset_iff.mpr ha,fun h => dif (mem_singleton.mp (h hb)).symm⟩
    obtain ⟨x,hx,out,y,hy,e⟩ := tr.2 _ sub (singleton_nonempty _)
    rw [mem_singleton] at hy out
    exact ⟨x,hx,out,hy ▸ e⟩
  obtain ⟨x,hx,_,e⟩ := nei i j hi hj ne
  obtain ⟨y,hy,_,g⟩ := nei j i hj hi ne.symm
  rcases few _ hx _ hi e _ hy _ hj g with k|k
  · exact ne k.2
  exact away (k.2.symm ▸ g)

theorem apart (hr : 1 ≤ r) (s : ∀ i j, G i j → G j i) (l : ∀ i, ¬G i i)
    (net : Network P G D r) (tree : Forest D G)
    (sub : T ⊆ D) (tr : Graph.Connected G T) (one : ∀ v ∈ T, P.Twin 1 v)
    (hi : i ∈ T) (hj : j ∈ T) (ne : i ≠ j) (away : ¬G i j)
    (left : LongAt P r i) (right : LongAt P r j) :
    Exact P.vertices (P.Edge G) (2*r+2) := by
  obtain ⟨E,u,c,a,keep⟩ := hull s tr one hi left
  exact backbone hr s l net tree (u.trans sub) a
    (twoOfApart c (keep _ hi left) (keep _ hj right) ne away)

/-- No non-unit pure power can have two separated sites in the same
connected part of the direct hub graph, at the maximal arm length. -/
theorem concentration {a b : ℕ} (hr : 1 ≤ r) (s : ∀ i j, G i j → G j i) (l : ∀ i, ¬G i i)
    (net : Network P G D r) (tree : Forest D G)
    (sub : T ⊆ D) (tr : Graph.Connected G T) (one : ∀ v ∈ T, P.Twin 1 v)
    (ap : 1 < a) (bp : 0 < b) (cop : Nat.Coprime a b)
    (rate : Substitution.HasPower P.vertices (P.Edge G) (1+(a:ℝ)/b)) :
    ∀ i ∈ T, ∀ j ∈ T, LongAt P r i → LongAt P r j → i=j ∨ G i j := by
  intro i hi j hj left right
  by_contra! ne
  have law := apart hr s l net tree sub tr one hi hj ne.1 ne.2 left right
  have u : Crossing.Units P.vertices (P.Edge G) r := fun _ _ g => .inr (law.unique.mp g)
  exact (Nat.ne_of_gt ap) (u.numerator (by omega) bp cop rate).1

end Rainbow.ArmClosure
