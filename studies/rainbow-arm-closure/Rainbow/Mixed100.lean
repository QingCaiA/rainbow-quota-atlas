import Rainbow.Supply100
import Rainbow.Attach100

/-! Freeze the highest components and then charge one layer for every
remaining base vertex. The occupied palette includes every previous pair. -/
open Finset Filter
namespace Rainbow.Substitution
open Spectrum Profile PruneRank Ranks
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
    {X D : Finset ℕ} {G : ℕ → ℕ → Prop} {c : V → V → C}
    {q j r x h L : ℕ} {S H : Finset V} {P : Profile}

def Closed (X D : Finset ℕ) (G : ℕ → ℕ → Prop) :=
  ∀ u ∈ X, ∀ v ∈ X, G u v → (u ∈ D ↔ v ∈ D)

def Fit (c : V → V → C) (H S : Finset V) (D X : Finset ℕ) (G : ℕ → ℕ → Prop) :=
  ∃ f : ℕ → V, (∀ i ∈ X, f i ∈ if i ∈ D then H else S) ∧
    Set.InjOn f ↑X ∧ Colours c X G f

omit [DecidableEq C] in
lemma insertOne {u : ℕ} {f : ℕ → V} {y : V}
    (sym : ∀ a b, c a b = c b a) (s : ∀ a b, G a b → G b a) (l : ∀ a, ¬ G a a)
    (fresh : u ∉ X) (light : u ∉ D)
    (one : ∀ a ∈ X, ∀ b ∈ X, G u a → G u b → a=b)
    (loc : ∀ i ∈ X, f i ∈ if i ∈ D then H else S)
    (inj : Set.InjOn f ↑X) (rain : Colours c X G f)
    (hy : y ∈ S) (out : y ∉ X.image f)
    (safe : ∀ v ∈ X, G u v → ∀ a ∈ X, ∀ b ∈ X, c (f v) y ≠ c (f a) (f b)) :
    Fit c H S D (insert u X) G := by
  let g := Function.update f u y
  have old (a) (ha : a ∈ X) : g a = f a :=
    Function.update_of_ne (show a ≠ u from fun e => fresh (e ▸ ha)) _ _
  have gu : g u = y := Function.update_self ..
  refine ⟨g,?_,?_,?_⟩
  · intro i hi
    rcases mem_insert.mp hi with rfl|m
    · rwa [gu,if_neg light]
    rw [old i m];exact loc i m
  · intro a ha b hb e
    rcases mem_insert.mp ha with rfl|m <;> rcases mem_insert.mp hb with rfl|n
    · rfl
    · rw [gu,old b n] at e
      exact (out (mem_image.mpr ⟨_,n,e.symm⟩)).elim
    · rw [old a m,gu] at e
      exact (out (mem_image.mpr ⟨_,m,e⟩)).elim
    rw [old _ m,old _ n] at e
    exact inj m n e
  intro a ha b hb ab v hv w hw vw eq
  have split (p z) (hp : p ∈ insert u X) (hz : z ∈ insert u X) (e : G p z) :
      (p ∈ X ∧ z ∈ X ∧ c (g p) (g z) = c (f p) (f z)) ∨
      ∃ t ∈ X, G u t ∧ c (g p) (g z) = c (f t) y ∧ ((p=u ∧ z=t) ∨ (p=t ∧ z=u)) := by
    rcases mem_insert.mp hp with rfl|p1
    · have z1 := (mem_insert.mp hz).resolve_left (fun h => l _ (h ▸ e))
      exact .inr ⟨z,z1,e,by rw [gu,old _ z1,sym],.inl ⟨rfl,rfl⟩⟩
    rcases mem_insert.mp hz with rfl|z1
    · exact .inr ⟨p,p1,s _ _ e,by rw [gu,old _ p1],.inr ⟨rfl,rfl⟩⟩
    exact .inl ⟨p1,z1,by rw [old _ p1,old _ z1]⟩
  rcases split a b ha hb ab with ⟨m,n,e⟩|⟨t,ht,hg,e,l1⟩ <;>
    rcases split v w hv hw vw with ⟨p,d,k⟩|⟨z,hz,hd,k,l2⟩
  · exact rain _ m _ n ab _ p _ d vw (e.symm.trans (eq.trans k))
  · exact (safe _ hz hd _ m _ n (k.symm.trans (eq.symm.trans e))).elim
  · exact (safe _ ht hg _ p _ d (e.symm.trans (eq.trans k))).elim
  have same := one _ ht _ hz hg hd
  subst z
  rcases l1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases l2 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp

set_option maxHeartbeats 1400000 in
theorem mixed (sym : ∀ a b, c a b = c b a) (s : ∀ a b, G a b → G b a) (l : ∀ a, ¬ G a a)
    (tree : Forest X G) (part : Closed X D G) (few : FewEdges D G)
    (big : q < H.card) (seed : (layer c h S h).Nonempty)
    (size : q*q ≤ h) (sub : X ⊆ range q) (room : j + X.card ≤ h) :
    Fit c H (layer c h S j) D X G := by
  induction X using Finset.strongInductionOn generalizing j with
  | _ X ih =>
    rcases (X \ D).eq_empty_or_nonempty with empty|ne
    · have active : X ⊆ D := sdiff_eq_empty_iff_subset.mp empty
      obtain ⟨f,loc,inj⟩ := chooseRoots big
      refine ⟨f,fun i hi => ?_,inj.mono (show (↑X : Set ℕ) ⊆ ↑(range q) from sub),?_⟩
      · rw [if_pos (active hi)];exact loc _ (sub hi)
      intro a ha b hb e v hv w hw g _
      exact few _ (active ha) _ (active hb) e _ (active hv) _ (active hw) g
    obtain ⟨u,hu,one⟩ := tree _ sdiff_subset ne
    obtain ⟨ux,light⟩ := mem_sdiff.mp hu
    let T := X.erase u
    have tr : T ⊆ X := erase_subset ..
    have card : T.card+1 = X.card := card_erase_add_one ux
    have hq : T.card ≤ q := (card_le_card (tr.trans sub)).trans (card_range q).le
    have current : Closed T D G := fun _ a _ b => part _ (tr a) _ (tr b)
    obtain ⟨f,loc,inj,rain⟩ := ih T (erase_ssubset ux)
      (fun Y m => tree Y (m.trans tr)) current (tr.trans sub) (j:=j+1) (by omega)
    have low (v) (hv : v ∈ T) (uv : G u v) : v ∈ X \ D :=
      mem_sdiff.mpr ⟨tr hv,fun h => light ((part _ ux _ (tr hv) uv).mpr h)⟩
    have only (a) (ha : a ∈ T) (b) (hb : b ∈ T) (e : G u a) (g : G u b) :=
      one _ (low _ ha e) _ (low _ hb g) e g
    obtain ⟨z,hz,atZ⟩ : ∃ z ∈ layer c h S (j+1), ∀ v ∈ T, G u v → f v = z := by
      by_cases ex : ∃ v ∈ T, G u v
      · obtain ⟨v,hv,e⟩ := ex
        exact ⟨f v,by simpa only [if_neg (mem_sdiff.mp (low _ hv e)).2] using loc v hv,
          fun i hi g => congrArg f (only _ hi _ hv g e)⟩
      obtain ⟨z,v⟩ := seed
      exact ⟨z,layer_nested c h S (by omega : j+1 ≤ h) v,fun i hi g => (ex ⟨i,hi,g⟩).elim⟩
    let F := (T ×ˢ T).image fun p => c (f p.1) (f p.2)
    have fs : F.card ≤ h := card_image_le.trans
      ((card_product T T).le.trans ((Nat.mul_le_mul hq hq).trans size))
    obtain ⟨y,hy,out,safe⟩ := layer_next hz (T.image f) F (card_image_le.trans (by omega)) fs
    have keep (i) (hi : i ∈ T) : f i ∈ if i ∈ D then H else layer c h S j := by
      by_cases a : i ∈ D
      · simpa only [if_pos a] using loc i hi
      rw [if_neg a]
      apply layer_nested c h S (Nat.le_succ j)
      simpa only [if_neg a] using loc i hi
    rw [← insert_erase ux]
    apply insertOne sym s l (not_mem_erase _ _) light only keep inj rain hy out
    intro v hv e a ha b hb hh
    rw [atZ _ hv e] at hh
    exact safe (mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,hh.symm⟩)

noncomputable def height (D : Finset ℕ) (r i : ℕ) := if i ∈ D then r else r-1
noncomputable def rounds (q : ℕ) := q*q+q+3
noncomputable def amount (q : ℕ) := rounds q*(5*rounds q)+q+1

theorem assemble (hr : 2 ≤ r) (px : 1 ≤ x)
    (s : ∀ i j, G i j → G j i) (l : ∀ i, ¬ G i i)
    (tree : Forest (range P.q) G) (part : Closed (range P.q) D G) (few : FewEdges D G)
    (cap : ∀ a < P.m, P.len a ≤ height D r (P.parent a))
    (supply : Reservoirs c S r x (budget r P.q P.m) (amount P.q)) :
    Graph.Copy c P.vertices (P.Edge G) := by
  let h := rounds P.q
  let L := budget r P.q P.m
  let U := EvenScale.centres c S (r-1) L
  have rich := supply.2 1 (by omega)
  have high := supply.2 0 (by omega)
  rw [Nat.sub_zero] at high
  have big : P.q < (EvenScale.centres c S r L).card :=
    lt_of_le_of_lt ((show P.q ≤ amount P.q by unfold amount;omega).trans
      (Nat.le_mul_of_pos_right _ (show 0 < quota r x 0 by unfold quota;positivity))) high
  have sub : U ⊆ S := fun _ e => (EvenScale.mem_centres.mp e).1
  have hp : 3 ≤ h := by unfold h rounds;omega
  have large : h*(5*h)*scale r x < U.card :=
    lt_of_le_of_lt (Nat.mul_le_mul (by unfold amount;change h*(5*h) ≤ h*(5*h)+P.q+1;omega)
      (show scale r x ≤ quota r x 1 by apply Nat.pow_le_pow_right px;omega)) rich
  rw [mul_assoc] at large
  have seed : (layer c h U h).Nonempty :=
    card_pos.mp (by have := retained supply.1 sub hp h;omega)
  obtain ⟨f,loc,inj,rain⟩ := mixed supply.1.sym s l tree part few big seed
    (by unfold h rounds;omega) Subset.rfl (j:=0) (by rw [card_range];unfold h rounds;omega)
  refine attach (S:=S) (r:=r) supply.1.sym cap (by intro i _;unfold height;split <;> omega)
    ⟨f,?_,inj,rain⟩
  intro i hi
  by_cases a : i ∈ D
  · simpa only [height,if_pos a] using loc i hi
  simpa only [height,if_neg a] using loc i hi

end Rainbow.Substitution
