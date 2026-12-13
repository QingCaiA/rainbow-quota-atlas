import Rainbow.Rotate
import Rainbow.SmallRow

/-!
# A monochromatic star has few exceptional leaves

At each exceptional leaf take a rainbow triangle through the centre, disjoint
from the leaf's forbidden colours. A new colour from the leaf into a deep
layer of the star lets us replace the closing spoke by a longer return path.
The same deep layer works for all leaves, even though their lists differ.
-/

open Finset
namespace Rainbow

variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S R U T : Finset V} {c : V → V → C} {B F : Finset C}
  {b A h j m l : ℕ} {w x y z : V} {i : C} {f : ℕ → V}

private lemma radial_step (p : f m ∈ core c T ∅ (2*(10*h))) (r : C)
    (size : m+1 ≤ h) (few : U.card ≤ h) (lim : F.card ≤ 2*h+1) :
    ∃ z ∈ T, z ∉ U ∧ z ∉ verts f m ∧ c (f m) z ∉ F ∧
      c (f m) z ∉ links c f m ∧ c (f m) z ≠ r := by
  have many := (mem_filter.mp p).2
  let E := ((verts f m ∪ U).image (c (f m)) ∪ insert r (links c f m)) ∪ F
  have small : E.card ≤ 2*(10*h) := by
    apply (card_union_le _ _).trans
    apply (Nat.add_le_add_right (card_union_le _ _) _).trans
    have a := (card_image_le (s := verts f m ∪ U) (f := c (f m))).trans
      (card_union_le _ _)
    have d := card_insert_le r (links c f m)
    have e := links_le c f m
    have u := verts_le f m
    omega
  obtain ⟨a,ha,out⟩ := not_subset.mp (show ¬ palette c T (f m) \ ∅ ⊆ E from
    fun e => (not_le_of_gt many) ((card_le_card e).trans small))
  obtain ⟨v,hv,rfl⟩ := mem_image.mp (mem_sdiff.mp ha).1
  simp only [E,mem_union,mem_insert,not_or] at out
  exact ⟨v,(mem_erase.mp hv).2,
    fun t => out.1.1 (mem_image_of_mem _ (mem_union_right _ t)),
    fun t => out.1.1 (mem_image_of_mem _ (mem_union_left _ t)),
    out.2,out.1.2.2,out.1.2.1⟩

private lemma radial_close (p : Trail c S F f m) (hm : 2 ≤ m)
    (hc : c (f m) (f 0) ∉ F) (d : c (f m) (f 0) ∉ links c f m) :
    RootCycle c S F (f 2) (m+1) := by
  rw [← snoc_old f (f 0) hm]
  refine rotate_root (f := snoc f m (f 0)) (i := 2) (by omega)
    (by rw [snoc_last,snoc_old _ _ (Nat.zero_le m)]) ?_ (p.diff_snoc d) ?_
  · intro a ha b hb e
    simp only [mem_coe,mem_range] at ha hb
    rw [snoc_old _ _ (Nat.le_of_lt_succ ha),snoc_old _ _ (Nat.le_of_lt_succ hb)] at e
    exact p.inj (mem_range.mpr ha) (mem_range.mpr hb) e
  · intro a ha
    rw [snoc_old _ _ (Nat.le_of_lt_succ ha)]
    refine ⟨p.sub _ (by omega),?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ha) with ha|rfl
    · rw [snoc_old _ _ (Nat.succ_le_of_lt ha)]; exact p.ok a ha
    · rwa [snoc_last]

private lemma radial_path (sym : ∀ a b, c a b = c b a)
    (few : U.card ≤ h) (lim : F.card ≤ 2*h+1)
    (p : Trail c (S \ U) F f m) (hm : 2 ≤ m)
    (star : R ⊆ nbr c S {i} (f 0)) (endpt : f m ∈ deep c R ∅ (10*h) j)
    (len : m+j+1 ≤ h) (ok : i ∉ F) (free : i ∉ links c f m) :
    RootCycle c (S \ U) F (f 2) (m+j+1) := by
  induction j generalizing f m with
  | zero =>
    have e := mem_singleton.mp (mem_nbr.mp (star endpt)).2.2
    apply radial_close p hm
    · rwa [sym,e]
    · rwa [sym,e]
  | succ j ih =>
    change f m ∈ core c (deep c R ∅ (10*h) j) ∅ (2*(10*h)) at endpt
    obtain ⟨v,hv,vu,vp,vf,vl,ne⟩ :=
      radial_step (f := f) (m := m) endpt i (by omega) few lim
    have vs := (mem_nbr.mp (star (deep_sub _ _ _ _ _ hv))).1
    have q := p.step (mem_sdiff.mpr ⟨vs,vu⟩) vp vf vl
    rw [show m+(j+1)+1 = m+1+j+1 by omega,← snoc_old f v hm]
    apply ih q (by omega)
    · rwa [snoc_old _ _ (Nat.zero_le m)]
    · rwa [snoc_last]
    · omega
    · rw [links_snoc,mem_insert]; exact fun d => d.elim ne.symm free

private lemma radial_layer (jle : j ≤ h) : deep c R ∅ (10*h) h ⊆ deep c R ∅ (10*h) j := by
  suffices ∀ n, j ≤ n → deep c R ∅ (10*h) n ⊆ deep c R ∅ (10*h) j from this h jle
  intro n hn
  induction hn with
  | refl => exact Subset.rfl
  | step _ ih => exact (filter_subset _ _).trans ih

private lemma radial_forces (sym : ∀ a b, c a b = c b a)
    (few : U.card ≤ h) (lim : F.card ≤ 2*h+1) (yu : y ∉ U)
    (listed : U.image (c y) ⊆ F) (hl : 3 ≤ l) (lh : l ≤ h)
    (hw : w ∈ S) (star : R ⊆ nbr c S {i} w) (hy : y ∈ R)
    (t : Blade c S y (w,x)) (yw : c y w ∉ F) (yx : c y x ∉ F) (wx : c w x ∉ F)
    (hz : z ∈ deep c R ∅ (10*h) h) (zy : z ≠ y)
    (out : c y z ∉ insert i (insert (c x y) (insert (c w x) F))) :
    RootCycle c (S \ U) F y l := by
  obtain ⟨ys,wy,red⟩ := mem_nbr.mp (star hy)
  have ri : c y w = i := (sym _ _).trans (mem_singleton.mp red)
  have ok : i ∉ F := ri ▸ yw
  have wk : w ∈ S \ U := mem_sdiff.mpr ⟨hw,fun u => yw (listed (mem_image_of_mem _ u))⟩
  have xk : x ∈ S \ U := mem_sdiff.mpr ⟨t.right,fun u => yx (listed (mem_image_of_mem _ u))⟩
  have yk : y ∈ S \ U := mem_sdiff.mpr ⟨ys,yu⟩
  have xy : c x y ∉ F := by rwa [sym]
  have ne : c x y ≠ c w x := by rw [sym x y]; exact t.second
  obtain ⟨f,p,f0,f2,e,v⟩ := seed wk xk t.lr wx yk wy t.vr.symm xy ne
  have free : i ∉ links c f 2 := by
    rw [e,mem_insert,mem_singleton,← ri,sym x y]
    exact fun a => a.elim t.spokes t.first
  by_cases short : l = 3
  · rw [short,← f2]
    apply radial_close p le_rfl
    · rwa [f2,f0]
    · rwa [f2,f0,ri]
  obtain ⟨zs,wz,_⟩ := mem_nbr.mp (star (deep_sub _ _ _ _ _ hz))
  simp only [mem_insert,not_or] at out
  have zx : z ≠ x := fun eq => out.2.1 ((congrArg (c y) eq).trans (sym y x))
  have zk : z ∈ S \ U :=
    mem_sdiff.mpr ⟨zs,fun u => out.2.2.2 (listed (mem_image_of_mem _ u))⟩
  have q := p.step zk (by rw [v]; simp [zy,zx,wz.symm]) (by rw [f2]; exact out.2.2.2)
    (by rw [f2,e,mem_insert,mem_singleton]; exact fun a => a.elim out.2.1 out.2.2.1)
  have done := radial_path (R := R) (i := i) (j := l-4) sym few lim q (by decide)
    (by rwa [snoc_old _ _ (Nat.zero_le 2),f0])
    (by rw [snoc_last]; exact radial_layer (by omega) hz) (by omega) ok
    (by rw [links_snoc,mem_insert,f2]; exact fun a => a.elim (Ne.symm out.1) free)
  rwa [snoc_old _ _ (le_refl 2),f2,show 2+1+(l-4)+1 = l by omega] at done

noncomputable def radialRate (h : ℕ) := 50*h^2 + 3*h + 7

theorem radial_bound {D : V → Finset C}
    (H : Caps c S B b A) (hh : 3 ≤ h)
    (size : ∀ v, (D v).card ≤ 2*h+1)
    (bad : ∀ v ∈ S, Blocked c S v (D v) h)
    (w : V) (hw : w ∈ S) (i : C) :
    ((nbr c S {i} w).filter fun y => w ∈ fault c S D y).card ≤ radialRate h * b := by
  let R := (nbr c S {i} w).filter fun y => w ∈ fault c S D y
  let T := deep c R ∅ (10*h) h
  have star : R ⊆ nbr c S {i} w := filter_subset _ _
  have rs : R ⊆ S := star.trans (filter_subset _ _)
  have tr : T ⊆ R := deep_sub _ _ _ _ _
  have small : ∀ y ∈ T, (palette c T y).card ≤ 2*h+4 := by
    intro y hy
    obtain ⟨_,x,_,t,yw,yx,wx⟩ := mem_fault.mp (mem_filter.mp (tr hy)).2
    obtain ⟨U,few,yu,listed,l,hl,lh,no⟩ := bad y (rs (tr hy))
    let L := insert i (insert (c x y) (insert (c w x) (D y)))
    have sub : palette c T y ⊆ L := by
      intro a ha
      obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
      obtain ⟨zy,zt⟩ := mem_erase.mp hz
      by_contra out
      exact no (radial_forces H.sym few (size y) yu listed hl lh hw
        star (tr hy) t yw yx wx zt zy out)
    apply (card_le_card sub).trans
    apply (card_insert_le _ _).trans
    have a := card_insert_le (c x y) (insert (c w x) (D y))
    have d := card_insert_le (c w x) (D y)
    have e := size y
    omega
  have cost : 2*T.card ≤ 2+3*(2*h+4)*b := low H (tr.trans rs) small
  have peelcost : R.card ≤ T.card + h*(5*(10*h)*b) :=
    deep_loss (H.sub rs Subset.rfl) (by omega) (by simp) h
  change R.card ≤ radialRate h * b
  unfold radialRate
  linarith only [cost,peelcost,H.pos]

end Rainbow
