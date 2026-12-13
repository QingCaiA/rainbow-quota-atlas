import Rainbow.Connect
import Rainbow.Root

/-! Two triangles and an available end. A forbidden fork implies rigidity
on each edge between available ends. -/
namespace Rainbow.ChainRate
open Finset
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {c : V → V → C} {S T : Finset V} {B : Finset C} {v w y z : V} {h b A : ℕ}

/-- w is the end where more cycles may be attached. -/
def Fork (c : V → V → C) (S : Finset V) (h : ℕ) : Prop :=
  ∃ w ∈ S, RootSupply c S w h ∧ ∃ y z, Blade c S w (y,z) ∧
    RootCycle c (S \ {w,z}) {c w y,c w z,c y z} y 3

lemma three_colours (a b d : C) : ({a,b,d} : Finset C).card ≤ 3 :=
  (card_insert_le _ _).trans (by have := card_insert_le b ({d} : Finset C); rw [card_singleton] at this; omega)

lemma rigid (hh : 3 ≤ h) (bad : ¬ Fork c S h)
    (hw : w ∈ S) (rw : RootSupply c S w h) (ry : RootSupply c S y h)
    (hy : y ∈ S) (hz : z ∈ S) (wy : w ≠ y) (wz : w ≠ z) (yz : y ≠ z)
    (d : c w y ≠ c w z) (e : c w y ≠ c y z) : c w z = c y z := by
  by_contra f
  have card : ({w,z} : Finset V).card ≤ h := (card_insert_le _ _).trans (by simp;omega)
  exact bad ⟨w,hw,rw,y,z,⟨hy,hz,wy,wz,yz,d,e,f⟩,
    ry _ _ card ((three_colours ..).trans hh) (by simp [wy.symm,yz]) _ le_rfl hh⟩

lemma rim {F : Finset C} (sym : ∀ x y, c x y = c y x)
    (hv : v ∈ T) (hy : y ∈ T) (hz : z ∈ T) (yv : y ≠ v) (yz : y ≠ z) (vz : v ≠ z)
    (a : c v y ∉ F) (d : c v z ∉ insert (c v y) F)
    (e : c y z ∉ insert (c v y) F) (diff : c y z ≠ c v z) :
    RootCycle c T F y 3 := by
  simp only [mem_insert,not_or] at d e
  obtain ⟨f,p,f0,f2,cols,_⟩ := seed hy hv yv (by rwa [sym] : c y v ∉ F) hz yz vz d.2
    (by rw [sym y v]; exact d.1)
  have ca : c (f 2) (f 0) ∉ F := by rw [f0,f2,sym z y];exact e.2
  have ne : c (f 2) (f 0) ∉ links c f 2 := by
    rw [f0,f2,sym z y,cols,sym y v,mem_insert,mem_singleton]
    exact fun j => j.elim diff e.1
  refine ⟨snoc f 2 (f 0),(snoc_old _ _ (Nat.zero_le 2)).trans f0,
    by rw [snoc_last,snoc_old _ _ (Nat.zero_le 2)],?_,p.diff_snoc ne,?_⟩
  · intro i hi j hj eq
    simp only [mem_coe,mem_range] at hi hj
    rw [snoc_old _ _ (by omega : i ≤ 2),snoc_old _ _ (by omega : j ≤ 2)] at eq
    exact p.inj (mem_range.mpr hi) (mem_range.mpr hj) eq
  · intro i hi
    rw [snoc_old _ _ (by omega : i ≤ 2)]
    refine ⟨p.sub _ (by omega),?_⟩
    rcases Nat.lt_or_eq_of_le (show i ≤ 2 by omega) with il | rfl
    · rw [snoc_old _ _ il]; exact p.ok i il
    · rw [snoc_last]; exact ca

/-- After choosing the page z of wy, finish the other triangle through vy. -/
lemma close_fork (sym : ∀ x y, c x y = c y x)
    (hw : w ∈ S) (rw : RootSupply c S w h) (hv : v ∈ S) (vw : v ≠ w) (vz : v ≠ z)
    (vy : v ≠ y) (p : Blade c S w (y,z)) (fin : FinishAt c (nbr c S B v) v 4 y)
    (d : c v y ≠ c w y) (e : c v y ≠ c w z) (f : c v y ≠ c y z) :
    Fork c S h := by
  let F : Finset C := {c w y,c w z,c y z}
  have a : c v y ∉ F := by simp [F,d,e,f]
  have u : ({w,y,z} : Finset V).card ≤ 4 := (three_colours ..).trans (by decide)
  have r : (insert (c v y) F).card ≤ 4 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right (three_colours ..) 1)
  obtain ⟨x,hx,free,cx,dx,diff⟩ := fin _ _ u r
  obtain ⟨xs,vx,_⟩ := mem_nbr.mp hx
  simp only [mem_insert,mem_singleton,not_or] at free
  refine ⟨w,hw,rw,y,z,p,rim sym (mem_sdiff.mpr ⟨hv,by simp [vw,vz]⟩)
    (mem_sdiff.mpr ⟨p.left,by simp [p.vl.symm,p.lr]⟩)
    (mem_sdiff.mpr ⟨xs,by simp [free]⟩) vy.symm (Ne.symm free.2.1) vx a dx cx diff⟩

end Rainbow.ChainRate
