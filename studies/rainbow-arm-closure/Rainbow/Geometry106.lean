import Rainbow.Ring106

open Finset
namespace Rainbow.Crossing
open Spectrum Profile
variable {n : ℕ} {P : Profile}

theorem connected (ne : 1 ≤ P.q) (n) : Graph.Connected (P.Edge (arc n)) P.vertices := by
  obtain ⟨nt,go⟩ := Profile.connected ne
  refine ⟨nt,?_⟩
  intro T sub pos
  obtain ⟨x,hx,out,y,hy,e⟩ := go T sub pos
  refine ⟨x,hx,out,y,hy,e.imp ?_ id⟩
  rintro ⟨i,a,j,b,h,t⟩
  exact ⟨i,a,j,b,.inl h,t⟩

lemma forget {u v : ℕ × ℕ} (e : P.Edge (arc n) u v) (pos : 0 < u.2) : P.Edge line u v := by
  rcases e with ⟨i,_,_,_,_,rfl,_⟩|a
  · simp [base] at pos
  exact .inr a

lemma onBase {i j} (e : P.Edge (arc n) (base i) (base j)) : arc n i j := by
  rcases e with ⟨a,_,b,_,g,l,t⟩|⟨a,_,x,y,g,l,t⟩
  · have h : i=a := congrArg Prod.fst l
    have k : j=b := congrArg Prod.fst t
    rwa [h,k]
  have h : 0=x := (congrArg Prod.snd l).trans (second ..)
  have k : 0=y := (congrArg Prod.snd t).trans (second ..)
  exact (g.1 (h.symm.trans k)).elim

theorem two (hn : 2 ≤ n) (count : P.q=n+1) : Two P.vertices (P.Edge (arc n)) := by
  classical
  constructor
  · intro T _ nt
    obtain ⟨x,hx,top⟩ := exists_max_image T Prod.snd nt
    by_cases pos : 0 < x.2
    · exact ⟨x,hx,(card_le_card (fun y hy => P.inward x y (forget (mem_filter.mp hy).2 pos) pos
        (top y (mem_filter.mp hy).1))).trans ((card_insert_le ..).trans (by simp))⟩
    have all (v) (h : v ∈ T) : v = base v.1 := Prod.ext rfl (show v.2 = 0 by have := top v h;omega)
    obtain ⟨z,hz,high⟩ := exists_max_image T Prod.fst nt
    refine ⟨z,hz,?_⟩
    have sub : T.filter (P.Edge (arc n) z) ⊆ {base (z.1-1),base 0} := by
      intro v hv
      obtain ⟨m,g⟩ := mem_filter.mp hv
      rw [all z hz,all v m] at g
      have e := onBase g
      have := high v m
      unfold arc line at e
      rw [all v m,mem_insert,mem_singleton]
      exact (show v.1=z.1-1 ∨ v.1=0 by omega).imp (congrArg _) (congrArg _)
    exact (card_le_card sub).trans ((card_insert_le ..).trans (by simp))
  intro small
  apply notForest hn
  intro X sub ne
  have xq : X ⊆ range P.q := by rwa [count]
  obtain ⟨x,hx,one⟩ := small (X.image base) (fun v hv => by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact base_in (mem_range.mp (xq hi))) (ne.image _)
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  refine ⟨i,hi,?_⟩
  intro a ha b hb g k
  exact congrArg Prod.fst (one _ (mem_image_of_mem _ ha) _ (mem_image_of_mem _ hb)
    (edge_base (mem_range.mp (xq hi)) (mem_range.mp (xq ha)) g)
    (edge_base (mem_range.mp (xq hi)) (mem_range.mp (xq hb)) k))

end Rainbow.Crossing
