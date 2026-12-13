import Rainbow.Mark
open Finset
namespace Rainbow.Nested
open Cuts
variable {V : Type*} [DecidableEq V] {k u v x t : ℕ}

noncomputable def toll (u v : ℕ) := edges v + v*(u-v)
def State (S : Finset V) (u v t : ℕ) (j : Fin k) (f : Money k) : Prop :=
  ∃ (c : V → V → Fin k) (Y : Finset V) (p : V → Fin k),
    (∀ x y, c x y = c y x) ∧
    (∀ i, mass c S {i} = 2*(f i + if i=j then toll u v else 0)) ∧
    Mark c S Y j p ∧ Y.card = u ∧
    ∀ d ≤ t, d ≤ v ∨ d=u → ∃ D ⊆ Y, D.card = d ∧
      (d ≤ v → ∀ y ∈ D, ∀ z ∈ Y, c y z = j) ∧
      ∀ y ∈ S, y ∉ Y → ∀ z ∈ D, c y z = p y

lemma initial (j : Fin k) (vu : v ≤ u) {f : Money k} (pl : Plan (u-v) f)
    (S : Finset V) (hu : S.card = u) : State S u v u j f := by
  obtain ⟨D,ds,dv⟩ := exists_subset_card_eq (show v ≤ S.card by omega)
  let Z := S \ D
  have cz : Z.card = u-v := by rw [show Z = _ from rfl,card_sdiff ds,hu,dv]
  obtain ⟨g,sym,m,free⟩ := Realization.on_set (show 1 ≤ k from by have := j.isLt;omega) pl Z cz
  let c := Realization.glue D (fun _ _ => j) g j
  have sc : ∀ a b, c a b = c b a := Realization.glue_sym (fun _ _ => rfl : ∀ x y : V, j=j) sym D j
  have fixed (a) (ha : a ∈ D) (b) : c a b = j := by simp [c,Realization.glue,ha]
  have rest (a) (ha : a ∉ D) (b) (hb : b ∉ D) : c a b = g a b := by
    simp [c,Realization.glue,ha,hb]
  refine ⟨c,S,fun _ => j,sc,?_,⟨fun _ h n => (n h).elim,?_,Subset.rfl⟩,hu,?_⟩
  · intro i
    have h := Realization.glue_mass (show Disjoint D Z from disjoint_sdiff)
      (fun _ _ => j) g j i
    rw [show D ∪ Z = S from union_sdiff_of_subset ds,m,dv,cz] at h
    have mono : mass (fun _ _ : V => j) D {i} = 2*(if i=j then edges v else 0) := by
      by_cases e : i=j
      · subst i
        have e : pairs (fun _ _ => j) D {j} = D.offDiag := by ext ⟨a,b⟩; simp [mem_offDiag]
        rw [mass,e,offDiag_card,dv,if_pos rfl]
        have := twice v
        omega
      have e' : pairs (fun _ _ => j) D {i} = ∅ := by ext ⟨a,b⟩; simp [Ne.symm e]
      rw [mass,e',card_empty,if_neg e]
    change mass c S {i} = _ at h
    rw [mono] at h
    rw [h,toll]
    split <;> omega
  · intro a ha b hb z blade
    by_cases ad : a ∈ D
    · exact fixed a ad b
    by_cases bd : b ∈ D
    · rw [sc]; exact fixed b bd a
    by_cases zd : z ∈ D
    · exact (blade.second (show c a z = c b z by rw [sc a z,sc b z,fixed z zd,fixed z zd])).elim
    apply False.elim
    apply free 3 le_rfl
    have ab := rest a ad b bd
    have az := rest a ad z zd
    have bz := rest b bd z zd
    obtain ⟨path,_,cl,r⟩ := ChainRate.rim sym (T:=Z) (F:=∅)
      (mem_sdiff.mpr ⟨hb,bd⟩) (mem_sdiff.mpr ⟨ha,ad⟩) (mem_sdiff.mpr ⟨blade.right,zd⟩)
      blade.vl blade.vr blade.lr (by simp) (by
        rw [sym b a,← ab,← bz];simp; exact blade.first.symm)
      (by rw [sym b a,← ab,← az];simp;exact blade.spokes.symm)
      (by rw [← az,← bz]; exact blade.second)
    exact ⟨path,cl,r⟩
  intro d _ ok
  by_cases h : d ≤ v
  · obtain ⟨T,td,ct⟩ := exists_subset_card_eq (show d ≤ D.card by omega)
    exact ⟨T,td.trans ds,ct,fun _ y hy z _ => fixed y (td hy) z,fun _ hy n => (n hy).elim⟩
  exact ⟨S,Subset.rfl,hu.trans (ok.resolve_left h).symm,fun a => (h a).elim,fun _ hy n => (n hy).elim⟩

lemma paint (j : Fin k) (vu : v ≤ u) {f : Money k} (pl : Rows u v t x f)
    (S : Finset V) (hu : S.card = u+x) : State S u v t j f := by
  induction pl generalizing S with
  | base p => exact initial j vu p S hu
  | @step b d y g _ le ok i a ih =>
    obtain ⟨w,hw⟩ := card_pos.mp (show 0 < S.card by omega)
    let T := S.erase w
    have ht : T.card = u+y := by have := card_erase_add_one hw;unfold T;omega
    have fresh : w ∉ T := by simp [T]
    obtain ⟨c,Y,p,sym,m,h,cy,pick⟩ := ih T ht
    obtain ⟨D,dy,cd,fix,all⟩ := pick d le ok
    have full (e : d=u) : D=Y := eq_of_subset_of_card_le dy (by omega)
    have sep (l) (hl : l ∈ D) (r) (hr : r ∈ Y) (no : r ∉ D) : c l r = j := by
      rcases ok with low|e
      · exact fix low l hl r hr
      · exact (no ((full e).symm ▸ hr)).elim
    have mark := stepMark sym h fresh dy i a all sep
    rw [show S = insert w T from (insert_erase hw).symm]
    refine ⟨_,_,_,esym sym _ _,?_,mark,cy,?_⟩
    · intro l
      rw [mass_step c fresh (dy.trans h.sub),m,cd,ht]
      dsimp only
      omega
    intro r rd ro
    obtain ⟨E,ey,ce,fix',all'⟩ : ∃ E ⊆ D, E.card = r ∧
        (r ≤ v → ∀ y ∈ E, ∀ z ∈ Y, c y z = j) ∧
        ∀ y ∈ T, y ∉ Y → ∀ z ∈ E, c y z = p y := by
      rcases ok with low|e
      · obtain ⟨E,ed,ce⟩ := exists_subset_card_eq (show r ≤ D.card by omega)
        exact ⟨E,ed,ce,fun _ l hl => fix low l (ed hl),fun l hl out z hz => all l hl out z (ed hz)⟩
      rw [full e]
      exact pick r (rd.trans le) ro
    have ne {l} (hl : l ∈ Y) : l ≠ w := fun e => fresh (e ▸ h.sub hl)
    refine ⟨E,ey.trans dy,ce,?_,?_⟩
    · intro low l hl z hz
      simp [extend,ne (dy (ey hl)),ne hz,fix' low l hl z hz]
    intro l hl out z hz
    rcases mem_insert.mp hl with rfl|lt
    · simp [extend,ey hz]
    simp [extend,show l ≠ w from fun e => fresh (e ▸ lt),ne (dy (ey hz)),all' l lt out z hz]
end Rainbow.Nested
