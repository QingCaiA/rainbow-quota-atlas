import Rainbow.Root
import Rainbow.SmallRow
import Rainbow.ListBound

/-!
# Extending cycles at a fixed root

Track the possible last neighbours, counting each vertex just once. If two
last neighbours both disappear at the next length, the edge joining them
can be tested in both directions.
-/
open Finset
namespace Rainbow
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
    {S T : Finset V} {v y z : V} {F B : Finset C} {c : V → V → C}
    {b A h s m l : ℕ} {f : ℕ → V}

structure EndPath (c : V → V → C) (T : Finset V) (F : Finset C) (v : V)
    (m : ℕ) (y : V) (f : ℕ → V) : Prop where
  trail : Trail c T F f m
  start : f 0 = v
  last : f m = y
  ne : v ≠ y
  free : c v y ∉ F
  fresh : c v y ∉ links c f m

noncomputable def endsAt (c : V → V → C) (T : Finset V) (F : Finset C) (v : V) (m : ℕ) := by
  classical
  exact T.filter fun y => ∃ f, EndPath c T F v m y f

omit [DecidableEq V] in
lemma mem_ends : y ∈ endsAt c T F v m ↔ y ∈ T ∧ ∃ f, EndPath c T F v m y f := by
  classical
  simp only [endsAt,mem_filter]

lemma EndPath.close (p : EndPath c T F v m y f) (sym : ∀ x z, c x z = c z x) :
    RootCycle c T F v (m+1) := by
  have d : c (f m) (f 0) ∉ links c f m := by rw [p.last,p.start,sym]; exact p.fresh
  refine ⟨snoc f m (f 0),by rw [snoc_old _ _ (Nat.zero_le m),p.start],
    by rw [snoc_last,snoc_old _ _ (Nat.zero_le m)], ?_, p.trail.diff_snoc d, ?_⟩
  · intro i hi j hj e
    simp only [mem_coe,mem_range] at hi hj
    rw [snoc_old _ _ (Nat.le_of_lt_succ hi),snoc_old _ _ (Nat.le_of_lt_succ hj)] at e
    exact p.trail.inj (mem_range.mpr hi) (mem_range.mpr hj) e
  · intro i hi
    rw [snoc_old _ _ (Nat.le_of_lt_succ hi)]
    refine ⟨p.trail.sub _ (by omega),?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|rfl
    · rw [snoc_old _ _ (Nat.succ_le_of_lt hi)]; exact p.trail.ok i hi
    · rw [snoc_last,p.last,p.start,sym]; exact p.free

private lemma stuck (p : EndPath c T F v m y f) (hz : z ∈ T)
    (miss : z ∉ endsAt c T F v (m+1)) (out : z ∉ verts f m)
    (col : c v z ∉ F ∪ links c f m) :
    c y z ∈ F ∪ links c f m ∨ c y z = c v z := by
  by_contra! no
  rw [mem_union,not_or] at col
  rw [mem_union,not_or] at no
  apply miss
  refine mem_ends.mpr ⟨hz,snoc f m z,?_,?_,snoc_last ..,?_,col.1,?_⟩
  · exact p.trail.step hz out (by rw [p.last];exact no.1.1) (by rw [p.last];exact no.1.2)
  · rw [snoc_old _ _ (Nat.zero_le m),p.start]
  · exact fun eq => out ((p.start.trans eq) ▸ mem_vert f (Nat.zero_le m))
  · rw [links_snoc,p.last,mem_insert]; exact fun a => a.elim no.2.symm col.2

noncomputable def lossRate (h s : ℕ) := 1 + 2*((h+1)+(h+1)*s) + 2*(3*h+1)

theorem end_step (H : Caps c S B b A) (sub : T ⊆ S) (hm : m ≤ h) (hf : F.card ≤ 2*h+1)
    (lim : ∀ i ∉ F, (nbr c S {i} v).card ≤ s*b) :
    (endsAt c T F v m).card ≤ (endsAt c T F v (m+1)).card + lossRate h s*b := by
  classical
  let Y := endsAt c T F v m \ endsAt c T F v (m+1)
  have yes (y) (hy : y ∈ Y) := mem_ends.mp (mem_sdiff.mp hy).1
  have yt : Y ⊆ T := fun _ hy => (yes _ hy).1
  have get (y : V) : ∃ f, y ∈ Y → EndPath c T F v m y f := by
    by_cases hy : y ∈ Y
    · obtain ⟨f,p⟩ := (yes _ hy).2
      exact ⟨f,fun _ => p⟩
    exact ⟨fun _ => v,fun h' => (hy h').elim⟩
  choose g P using get
  let L := fun y => F ∪ links c (g y) m
  let I := fun y => insert (c v y) (links c (g y) m)
  let N := fun i => nbr c S {i} v
  let E := fun y => verts (g y) m ∪ (I y).biUnion N
  have size (y) (_ : y ∈ Y) : (L y).card ≤ 3*h+1 :=
    (card_union_le ..).trans (by have := links_le c (g y) m; omega)
  have few (y) (hy : y ∈ Y) : (E y).card ≤ (h+1)+(h+1)*(s*b) := by
    apply (card_union_le _ _).trans
    apply Nat.add_le_add ((verts_le ..).trans (by omega))
    have num : (I y).card ≤ h+1 := (card_insert_le ..).trans (by
      have := links_le c (g y) m; omega)
    apply le_trans _ (Nat.mul_le_mul_right _ num)
    apply card_biUnion_le_card_mul
    intro i hi
    apply lim
    rcases mem_insert.mp hi with rfl|e
    · exact (P y hy).free
    exact disjoint_left.mp (P y hy).trail.clean e
  have good (y) (hy : y ∈ Y) (z) (hz : z ∈ Y) (a : z ∉ E y) :
      (c y z ∈ L y ∨ c y z = c v z) ∧ c v z ≠ c v y := by
    have n : c v z ∉ I y := fun e => a (mem_union_right _ (mem_biUnion.mpr
      ⟨_,e,mem_nbr.mpr ⟨sub (yt hz),(P z hz).ne,mem_singleton_self _⟩⟩))
    rw [show I y = insert (c v y) (links c (g y) m) from rfl,mem_insert,not_or] at n
    exact ⟨stuck (P y hy) (yt hz) (mem_sdiff.mp hz).2 (fun t => a (mem_union_left _ t))
      (fun t => (mem_union.mp t).elim (P z hz).free n.2),n.1⟩
  have hit (y) (hy : y ∈ Y) (z) (hz : z ∈ Y) (_ : y ≠ z) (a : z ∉ E y) (e : y ∉ E z) :
      c y z ∈ L y := by
    obtain ⟨d,ne⟩ := good y hy z hz a
    rcases d with d|d
    · exact d
    have r := (good z hz y hy e).1
    rw [H.sym z y,d] at r
    exact ((mem_union.mp (r.resolve_right ne)).elim (P z hz).free (P z hz).fresh).elim
  have bound : Y.card ≤ lossRate h s*b := by
    apply (sparse_lists H (yt.trans sub) L E size few hit).trans
    unfold lossRate
    linarith only [H.pos,Nat.mul_le_mul_left h H.pos]
  have e : (endsAt c T F v m).card ≤ Y.card + (endsAt c T F v (m+1)).card :=
    card_le_card_sdiff_add_card
  omega

theorem thin_bound (H : Caps c S B b A) {D : V → Finset C}
    (hv : v ∈ S) (bad : Blocked c S v (D v) h) (size : (D v).card ≤ 2*h+1)
    (lim : ∀ i ∉ D v, (nbr c S {i} v).card ≤ s*b) :
    (fault c S D v).card ≤ h*lossRate h s*b := by
  obtain ⟨U,_,vu,listed,l,hl,lh,no⟩ := bad
  let T := S \ U
  let Y := endsAt c T (D v) v
  have zero : (Y (l-1)).card = 0 := by
    apply card_eq_zero.mpr
    apply subset_empty.mp
    intro y hy
    exfalso
    obtain ⟨_,f,p⟩ := mem_ends.mp hy
    have q := p.close H.sym
    rw [Nat.sub_add_cancel (by omega : 1 ≤ l)] at q
    exact no q
  have back (d : ℕ) (a : d ≤ l-1) :
      (Y (l-1-d)).card ≤ d*lossRate h s*b := by
    induction d with
    | zero => simp [zero]
    | succ d ih =>
      apply (end_step H (show T ⊆ S from sdiff_subset) (by omega) size lim).trans
      rw [show l-1-d.succ+1 = l-1-d by omega,Nat.succ_mul,add_mul]
      exact Nat.add_le_add_right (ih (by omega)) _
  have sb : fault c S D v ⊆ Y 2 := by
    intro y hy
    obtain ⟨ys,x,xs,t,dy,dx,xy⟩ := mem_fault.mp hy
    have yt : y ∈ T := mem_sdiff.mpr ⟨ys,fun d => dy (listed (mem_image_of_mem _ d))⟩
    have xt : x ∈ T := mem_sdiff.mpr ⟨xs,fun d => dx (listed (mem_image_of_mem _ d))⟩
    obtain ⟨f,p,e,r,linksEq,_⟩ := seed (mem_sdiff.mpr ⟨hv,vu⟩) xt t.vr dx yt t.vl t.lr.symm
      (by rw [H.sym];exact xy) (by rw [H.sym];exact t.second.symm)
    refine mem_ends.mpr ⟨yt,f,p,e,r,t.vl,dy,?_⟩
    rw [linksEq,H.sym x y,mem_insert,mem_singleton]
    exact fun j => j.elim t.first t.spokes
  have z := back (l-3) (by omega)
  rw [show l-1-(l-3) = 2 by omega] at z
  exact (card_le_card sb).trans (z.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (by omega))))

end Rainbow
