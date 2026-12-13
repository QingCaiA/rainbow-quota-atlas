import Rainbow.Convex100
import Rainbow.Mixed100

open Finset Filter
namespace Rainbow.Substitution
open Spectrum Profile Ranks PruneRank
variable {W : Type*} {X D : Finset ℕ} {G : ℕ → ℕ → Prop}
    {P : Profile} {r k : ℕ} {T : Finset W} {J : W → W → Prop}

/-- A top part of the base. Outside it all arms are strictly shorter.
A top vertex without a pair of longest arms must have two top neighbours. -/
structure Frame (P : Profile) (G : ℕ → ℕ → Prop) (X D : Finset ℕ) (r : ℕ) : Prop where
  sub : D ⊆ X
  anchor : ∃ i ∈ D, P.Twin r i
  cut : Closed X D G
  cap : ∀ a < P.m, P.parent a ∈ X → P.len a ≤ height D r (P.parent a)
  held : ∀ i ∈ D, P.Twin 1 i ∧
    (P.Twin r i ∨ ∃ v ∈ D, ∃ w ∈ D, v ≠ w ∧ G i v ∧ G i w)

lemma Frame.bounded (t : Frame P G (range P.q) D r) : P.Bounded r := by
  intro a ha
  exact (t.cap _ ha (mem_range.mpr (P.valid _ ha))).trans
    (by unfold height;split <;> omega)

theorem blockade (hr : 1 ≤ r) (sub : D ⊆ range P.q)
    (held : ∀ i ∈ D, P.Twin 1 i ∧
      (P.Twin r i ∨ ∃ v ∈ D, ∃ w ∈ D, v ≠ w ∧ G i v ∧ G i w))
    (many : ¬ FewEdges D G) : Conflict P.vertices (P.Edge G) r := by
  have atBase (i) (h : i ∈ D) := mem_range.mp (sub h)
  have edge (i) (a : i ∈ D) (j) (b : j ∈ D) (e : G i j) := edge_base (atBase _ a) (atBase _ b) e
  have m (i) (h : i ∈ D) := mem_image_of_mem base h
  have supp : Supported P.vertices (P.Edge G) (Deep P.vertices (P.Edge G) (r-1)) (D.image base) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    refine ⟨(held i hi).1.hub le_rfl,?_⟩
    rcases (held i hi).2 with a|⟨v,hv,w,hw,ne,e,g⟩
    · exact .inl (a.survive (by omega)).1
    exact .inr ⟨_,m v hv,_,m w hw,fun eq => ne (congrArg Prod.fst eq),edge i hi v hv e,edge i hi w hw g⟩
  refine ⟨D.image base,fun _ hx => close supp hx,fun few => many ?_⟩
  intro a ha b hb e v hv w hw g
  simpa only [base,Prod.mk.injEq,and_true] using
    few _ (m _ ha) _ (m _ hb) (edge _ ha _ hb e) _ (m _ hv) _ (m _ hw) (edge _ hv _ hw g)

theorem evenCase (hr : 1 ≤ r) (s : ∀ i j, G i j → G j i) (l : ∀ i, ¬ G i i)
    (tree : Forest (range P.q) G) (short : P.Bounded r)
    (hit : Conflict P.vertices (P.Edge G) r) : EvenLaw P.vertices (P.Edge G) r := by
  obtain ⟨M,p,ev⟩ := Profile.even_lower hr s l tree short
  refine ⟨M,p,?_⟩
  filter_upwards [ev,eventually_ge_atTop 1] with k z hk
  obtain ⟨n,b,e,v,_,all⟩ := z
  obtain ⟨N,u,hi⟩ := Substitution.upper hr (P.loop l) hit hk
  have low : n < N := by
    by_contra! ge
    obtain ⟨c,sc,eq,free⟩ := u.1 n ge e v
    exact free (all c ⟨sc,eq⟩)
  exact ⟨N,u,b.trans_lt (Nat.cast_lt.mpr low),hi⟩

theorem oddCase (hr : 2 ≤ r) (s : ∀ i j, G i j → G j i) (l : ∀ i, ¬ G i i)
    (tree : Forest (range P.q) G) (t : Frame P G (range P.q) D r)
    (few : FewEdges D G) : Law P.vertices (P.Edge G) r := by
  obtain ⟨i,_,twin⟩ := t.anchor
  obtain ⟨M,p,ev⟩ := supplyVector hr (budget r P.q P.m) (amount P.q)
  refine ⟨M,p,?_⟩
  filter_upwards [ev,eventually_ge_atTop 1] with k z hk
  obtain ⟨x,px,b,e,v,_,all⟩ := z
  obtain ⟨N,u,hi⟩ := PruneRank.upper hr (P.loop l) (odd_conflict hr twin) hk
  have low : size r x < N := by
    by_contra! ge
    obtain ⟨c,sc,eq,free⟩ := u.1 _ ge e v
    exact free (assemble hr px s l tree t.cut few
      (fun a ha => t.cap a ha (mem_range.mpr (P.valid a ha))) (all c ⟨sc,eq⟩))
  exact ⟨N,u,b.trans_lt (Nat.cast_lt.mpr low),hi⟩

noncomputable def power (d : ℕ) : ℝ := 1+1/(d:ℝ)

def Exact (T : Finset W) (J : W → W → Prop) (d : ℕ) :=
  (∀ k, 1 ≤ k → Start T J k (start T J k)) ∧
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ K : ℕ, ∀ k ≥ K,
      c*(k:ℝ)^power d ≤ start T J k ∧ (start T J k:ℝ) ≤ C*(k:ℝ)^power d

lemma exactOf {d : ℕ} {C : ℝ} (cp : 0 < C)
    (finite : ∀ k, 1 ≤ k → ∃ N, Start T J k N)
    (bounds : ∃ M : ℕ, 0 < M ∧ ∀ᶠ k : ℕ in atTop, ∃ N : ℕ,
      Start T J k N ∧ (k:ℝ)^power d/M < N ∧ (N:ℝ) ≤ C*(k:ℝ)^power d) : Exact T J d := by
  obtain ⟨M,p,ev⟩ := bounds
  obtain ⟨K,t⟩ := eventually_atTop.mp ev
  refine ⟨?_,(M:ℝ)⁻¹,C,by positivity,cp,K,?_⟩
  · intro k hk
    obtain ⟨N,h⟩ := finite k hk
    rw [h.eq];exact h
  intro k hk
  obtain ⟨N,h,lo,hi⟩ := t k hk
  rw [h.eq,inv_mul_eq_div]
  exact ⟨lo.le,hi⟩

lemma evenExact (hr : 1 ≤ r) (s : ∀ i j, G i j → G j i) (l : ∀ i, ¬ G i i)
    (tree : Forest (range P.q) G) (short : P.Bounded r)
    (hit : Conflict P.vertices (P.Edge G) r) : Exact P.vertices (P.Edge G) (2*r+2) := by
  apply exactOf (C:=16*(r:ℝ)+19) (by positivity)
  · intro k hk
    obtain ⟨N,h,_⟩ := Substitution.upper hr (P.loop l) hit hk
    exact ⟨N,h⟩
  simpa only [EvenLaw,power,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using evenCase hr s l tree short hit

theorem classify (hr : 2 ≤ r) (s : ∀ i j, G i j → G j i) (l : ∀ i, ¬ G i i)
    (tree : Forest (range P.q) G) (t : Frame P G (range P.q) D r) :
    (FewEdges D G → Exact P.vertices (P.Edge G) (2*r+1)) ∧
    (¬ FewEdges D G → Exact P.vertices (P.Edge G) (2*r+2)) := by
  constructor
  · intro few
    apply exactOf (C:=16*(r:ℝ)+11) (by positivity)
    · intro k hk
      obtain ⟨_,_,a⟩ := t.anchor
      obtain ⟨N,h,_⟩ := PruneRank.upper hr (P.loop l) (odd_conflict hr a) hk
      exact ⟨N,h⟩
    simpa only [Law,power,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using oddCase hr s l tree t few
  exact fun many => evenExact (by omega : 1 ≤ r) s l tree t.bounded (blockade (by omega) t.sub t.held many)

theorem Exact.ratio {Z : Type*} {U : Finset Z} {A : Z → Z → Prop} {d e : ℕ}
    (p : Exact T J d) (q : Exact U A e) (hd : 0 < d) (lt : d < e) :
    Tendsto (fun k => (start U A k:ℝ)/start T J k) atTop (nhds 0) := by
  obtain ⟨c,_,cp,_,I,low⟩ := p.2
  obtain ⟨_,C,_,pC,K,high⟩ := q.2
  have gap : power e < power d := by
    unfold power
    apply add_lt_add_left
    exact one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast lt)
  have g : Tendsto (fun k : ℕ => (k:ℝ)^(power d-power e)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr gap)).comp tendsto_natCast_atTop_atTop
  have t : Tendsto (fun k : ℕ => (C/c)/(k:ℝ)^(power d-power e)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop g
  apply squeeze_zero' (Eventually.of_forall fun k => by positivity) _ t
  filter_upwards [eventually_ge_atTop I,eventually_ge_atTop K,eventually_ge_atTop 1] with k hik hkk hk
  have kp : 0 < (k:ℝ) := by positivity
  have pos : 0 < (start T J k:ℝ) := lt_of_lt_of_le (by positivity) (low k hik).1
  rw [div_le_div_iff₀ pos (by positivity)]
  apply le_trans (mul_le_mul_of_nonneg_right (high k hkk).2 (by positivity))
  rw [mul_assoc,← Real.rpow_add kp,add_sub_cancel]
  rw [div_mul_eq_mul_div,le_div_iff₀ cp,mul_assoc,mul_comm ((k:ℝ)^power d)]
  exact mul_le_mul_of_nonneg_left (low k hik).1 (by positivity)

end Rainbow.Substitution
