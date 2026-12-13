import Rainbow.Five106
import Rainbow.Embed

/-! Lengthening a five-edge connection by paying one colour and one
vertex per step. Only the last endpoint must pass the layer test. -/
open Finset
namespace Rainbow.Crossing
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {c : V → V → C} {S T U : Finset V} {B F : Finset C}
  {E : Finset (V × V)} {d b A h N m j l : ℕ} {v w : V}

theorem extend (sym : ∀ a b, c a b = c b a) (sub : T ⊆ S)
    (base : ∀ y ∈ T, v ≠ y → Five c S h v y)
    (endpt : w ∈ layer c h T j) (ne : v ≠ w) (vu : v ∉ U) (wu : w ∉ U)
    (u : U.card+j+1 ≤ h) (f : F.card+j ≤ h) :
    ∃ g, Trail c (S \ U) F g (5+j) ∧ g 0=v ∧ g (5+j)=w := by
  induction j generalizing w U F with
  | zero => exact base w endpt ne U F (by omega) (by omega) vu wu
  | succ j ih =>
    have ub := card_insert_le w U
    obtain ⟨y,hy,out,ink⟩ := layer_next endpt (insert v (insert w U)) F
      ((card_insert_le ..).trans (by omega)) (by omega)
    simp only [mem_insert,not_or] at out
    obtain ⟨g,t,g0,gy⟩ := ih (w:=y) (U:=insert w U) (F:=insert (c w y) F)
      hy (Ne.symm out.1) (by simp [ne,vu]) (by simp [out.2.1,out.2.2])
      (by omega) (by have := card_insert_le (c w y) F;omega)
    have old : Trail c (S \ U) F g (5+j) :=
      ⟨t.inj,t.diff,fun i hi => sdiff_subset_sdiff Subset.rfl (subset_insert ..) (t.sub _ hi),
        fun i hi a => t.ok i hi (mem_insert_of_mem a)⟩
    have fresh : w ∉ verts g (5+j) := by
      intro t'
      obtain ⟨i,hi,e⟩ := mem_image.mp t'
      exact (mem_sdiff.mp (t.sub _ (Nat.le_of_lt_succ (mem_range.mp hi)))).2
        (by rw [e];exact mem_insert_self ..)
    have clear : c (g (5+j)) w ∉ links c g (5+j) := by
      rw [gy,sym]
      intro p
      obtain ⟨i,hi,e⟩ := mem_image.mp p
      exact t.ok _ (mem_range.mp hi) (mem_insert.mpr (.inl e))
    refine ⟨_,old.step (mem_sdiff.mpr ⟨sub (layer_sub _ _ _ _ endpt),wu⟩) fresh
      (by rwa [gy,sym]) clear,?_,snoc_last ..⟩
    rwa [snoc_old _ _ (Nat.zero_le _)]

noncomputable def height (m : ℕ) := 2*m+3
noncomputable def loss (m : ℕ) := height m*(5*height m)

theorem Sample.long (s : Sample c S T B E b A d N h)
    (sub : T ⊆ S) (room : height m+4 ≤ h)
    {Z : ℕ} (enough : (Z+loss m*b)*d ≤ N) :
    ∃ Y ⊆ T, Z < Y.card ∧ ∀ v ∈ Y, ∀ w ∈ Y, v ≠ w → Channel c S 5 m v w := by
  let P := hubs c T E N h
  let Y := layer c (height m) P (height m)
  have ps : P ⊆ T := fun _ e => (mem_hubs.mp e).1
  have yp : Y ⊆ P := layer_sub ..
  have big : Z+loss m*b < P.card := by
    by_contra! no
    exact (not_lt_of_ge ((Nat.mul_le_mul_right d no).trans enough)) s.plentiful
  have keep : P.card ≤ Y.card+loss m*b := by
    have cap := s.cap.sub (ps.trans sub) (show (∅ : Finset C) ⊆ B from empty_subset _)
    have t := deep_loss cap (show 3 ≤ height m by unfold height;omega) (F:=∅) (by simp) (height m)
    rw [← mul_assoc] at t
    exact t
  refine ⟨Y,yp.trans ps,by omega,?_⟩
  intro v hv w hw ne U F u f vu wu l lo hi
  have base (y) (hy : y ∈ P) (diff : v ≠ y) :=
    s.five room (sub (ps (yp hv))) (sub (ps hy)) diff (mem_hubs.mp (yp hv)).2 (mem_hubs.mp hy).2
  have endpt : w ∈ layer c (height m) P (l-5) :=
    layer_nested c _ P (by unfold height;omega : l-5 ≤ height m) hw
  have t := Crossing.extend (F:=F) s.cap.sym (ps.trans sub) base endpt ne vu wu
    (by unfold height;omega) (by unfold height;omega)
  rwa [show 5+(l-5)=l by omega] at t

end Rainbow.Crossing
