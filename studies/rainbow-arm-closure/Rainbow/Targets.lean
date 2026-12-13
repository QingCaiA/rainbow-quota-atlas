import Rainbow.Separation

open Finset
namespace Rainbow.Cascade
open ChainRate

def AtMost (m d : ℕ) : Prop := by
  classical
  exact ∀ T ⊆ range (2*m+1), T.Nonempty → ∃ x ∈ T, (T.filter (loose m x)).card ≤ d

theorem targets {m : ℕ} (hm : 0 < m) :
    (range (2*m+1)).card = 2*m+1 ∧
    (∀ i ∈ range 3, ∀ j ∈ range 3, i ≠ j → loose m i j) ∧
    AtMost m 2 ∧ ¬ AtMost m 1 := by
  classical
  have tri (i) (hi : i ∈ range 3) (j) (hj : j ∈ range 3) (ne : i ≠ j) : loose m i j := by
    have := mem_range.mp hi
    have := mem_range.mp hj
    exact ⟨ne,0,hm,by omega,by omega,by omega,by omega⟩
  refine ⟨card_range _,tri,?_,?_⟩
  · intro T _ nt
    let x := T.max' nt
    refine ⟨x,max'_mem ..,?_⟩
    have sub : T.filter (loose m x) ⊆ {x-1,x-2} := by
      intro y hy
      obtain ⟨yt,ne,i,_,a,b,u,v⟩ := mem_filter.mp hy
      have le : y ≤ x := le_max' T y yt
      rw [mem_insert,mem_singleton]
      omega
    exact (card_le_card sub).trans ((card_insert_le ..).trans (by simp))
  intro h
  obtain ⟨x,hx,l⟩ := h (range 3) (range_mono (by omega)) (by simp)
  have sub : (range 3).erase x ⊆ (range 3).filter (loose m x) := by
    intro y hy
    have r := mem_erase.mp hy
    exact mem_filter.mpr ⟨r.2,tri x hx y r.2 r.1.symm⟩
  have z := (card_le_card sub).trans l
  rw [card_erase_of_mem hx,card_range] at z
  omega

end Rainbow.Cascade
