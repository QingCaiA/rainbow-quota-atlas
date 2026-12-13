import Rainbow.Upper92
import Rainbow.Stripe66
import Rainbow.LinearLower
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
The two-star allocation of rainbow-defect (Stripe66) places every hub in
the right part, whose internal edges use the colour at their first endpoint.
This restricts the entire induced graph on the hubs, even its edges which
are in no triangle. The minimum-degree test is taken inside the target.
-/

open Finset Filter
namespace Rainbow.PruneRank
open Book Stripe66
variable {W : Type*} {S : Finset W} {G : W → W → Prop}
  {k n b : ℕ} {p s : Fin k → Fin k} {q : Fin b → Fin k} {d : Fin k → ℕ}

/-- Some nonempty set of hubs has at least two neighbours per vertex inside it. -/
def HubCore (S : Finset W) (G : W → W → Prop) :=
  ∃ A : Finset W, A.Nonempty ∧ ∀ x ∈ A, Hub S G x ∧
    ∃ y ∈ A, ∃ z ∈ A, y ≠ z ∧ G x y ∧ G x z

def Linear (S : Finset W) (G : W → W → Prop) :=
  ∃ D : ℕ, 0 < D ∧ ∀ᶠ k : ℕ in atTop, ∃ N : ℕ,
    IsLeast {n | Graph.Universal S G k n} N ∧ k ≤ D*N ∧ N ≤ 2*k

theorem Persistent.core (h : Persistent S G) : HubCore S G := by
  obtain ⟨A,_,ne,deg⟩ := h
  refine ⟨A,ne,?_⟩
  intro x hx
  obtain ⟨y,hy,z,hz,n,a,b⟩ := deg x hx
  exact ⟨a.1,y,hy,z,hz,n,a.2.2.elim (fun _ t => t.2.2.2.1),
    b.2.2.elim (fun _ t => t.2.2.2.1)⟩

noncomputable def stripes (p s : Fin k → Fin k) (q : Fin b → Fin k) (d : Fin k → ℕ) :=
  paint p (fun y : Fin b => y) q (stripe p s d)

lemma left_mark (mono : Monotone d) {i : Fin k} {y z : Fin k ⊕ Fin b}
    (blade : Blade (stripes p s q d) univ (.inl i) (y,z)) :
    stripes p s q d (.inl i) y = s i ∨ stripes p s q d (.inl i) z = s i := by
  have mixed (u : Fin k) (v : Fin b)
      (dif : p (min i u) ≠ stripe p s d i v)
      (dif' : p (min i u) ≠ stripe p s d u v) : stripe p s d i v = s i := by
    rcases le_total i u with l|l
    · rw [min_eq_left l] at dif
      exact if_pos (by by_contra h; exact dif (if_neg h).symm)
    rw [min_eq_right l] at dif'
    have h : v.val < d u := by by_contra h; exact dif' (if_neg h).symm
    exact if_pos (h.trans_le (mono l))
  rcases y with j|u <;> rcases z with t|v
  · rcases le_total i j with l|l
    · rcases le_total i t with e|e
      · exact (blade.spokes (by simp [stripes,paint,min_eq_left e,min_eq_left l])).elim
      exact (blade.second (by simp [stripes,paint,min_eq_right e,min_eq_right (e.trans l)])).elim
    rcases le_total j t with e|e
    · exact (blade.first (by simp [stripes,paint,min_eq_right l,min_eq_left e])).elim
    exact (blade.second (by simp [stripes,paint,min_eq_right e,min_eq_right (e.trans l)])).elim
  · exact .inr (mixed j v blade.spokes blade.first)
  · exact .inl (mixed t u (Ne.symm blade.spokes) blade.second)
  · by_cases h : u.val < d i
    · exact .inl (if_pos h)
    by_cases h' : v.val < d i
    · exact .inr (if_pos h')
    exact (blade.spokes ((if_neg h).trans (if_neg h').symm)).elim

theorem no_hub_core (mono : Monotone d) (loop : ∀ x, ¬ G x x)
    (cp : Graph.Copy (stripes p s q d) S G) : ¬ HubCore S G := by
  obtain ⟨f,inj,prop⟩ := cp
  have rain : Colours (stripes p s q d) S G f := prop
  rintro ⟨A,ne,dense⟩
  have right (x) (hx : x ∈ A) : ∃ u, f x = .inr u := by
    cases eq : f x with
    | inr u => exact ⟨u,rfl⟩
    | inl i =>
      exfalso
      apply rain.clash (dense x hx).1 (s i)
      intro y z t
      have blade := rain.blade loop inj t
      rw [eq] at blade ⊢
      exact left_mark mono blade
  let rank := fun x => Sum.elim (fun _ => 0) Fin.val (f x)
  obtain ⟨x,hx,low⟩ := exists_min_image A rank ne
  obtain ⟨i,hi⟩ := right x hx
  have same (y) (hy : y ∈ A) : stripes p s q d (f x) (f y) = q i := by
    obtain ⟨j,hj⟩ := right y hy
    have e := low y hy
    unfold rank at e
    rw [hi,hj] at e ⊢
    exact congrArg q (min_eq_left (show i ≤ j from e))
  obtain ⟨m,y,hy,z,hz,diff,a,b⟩ := dense x hx
  exact diff ((rain _ m.1 _ (dense _ hy).1.1 a _ m.1 _ (dense _ hz).1.1 b
    ((same y hy).trans (same z hz).symm)).elim (fun t => t.2) (fun t => t.2.trans t.1))

/-- The two-star construction is simultaneous over all targets. -/
theorem stripe_realization (hk : 1 ≤ k) (hn : 2*k ≤ n)
    (w : Fin k → ℕ) (sum : (∑ i,w i) = n.choose 2) :
    ∃ c : Fin n → Fin n → Fin k, Matches w c ∧
      ∀ (A : Type*) (X : Finset A) (H : A → A → Prop),
        (∀ x, ¬ H x x) → Graph.Copy c X H → ¬ HubCore X H := by
  let b := n-k
  have eb : k+b = n := by unfold b; omega
  obtain ⟨p,s,q,d,mono,eq⟩ := Stripe66.allocate (b:=b) hk (by omega) w (by rw [eb]; exact sum)
  let e : Fin n ≃ Fin k ⊕ Fin b := Fintype.equivOfCardEq (by simp [eb])
  let c := stripes p s q d
  refine ⟨fun x y => c (e x) (e y),⟨fun _ _ => paint_sym _ _ _ _ _ _,
    fun i => (Unequal.transport e c i).trans (eq i)⟩,?_⟩
  rintro Z Y H loop ⟨g,inj,rain⟩
  exact no_hub_core (p:=p) (s:=s) (q:=q) mono loop
    ⟨e ∘ g,fun _ hx _ hy h => inj hx hy (e.injective h),rain⟩

theorem HubCore.bound (h : HubCore S G) (loop : ∀ x, ¬ G x x) (hk : 1 ≤ k) :
    Graph.Universal S G k (2*k) := by
  intro n hn w sum
  obtain ⟨c,⟨sc,m⟩,free⟩ := stripe_realization hk hn w sum
  exact ⟨c,sc,m,fun cp => free _ S G loop cp h⟩

theorem HubCore.linear (h : HubCore S G) (loop : ∀ x, ¬ G x x) : Linear S G := by
  classical
  obtain ⟨D,p,low⟩ := Graph.linear_lower S G loop
  refine ⟨D,p,?_⟩
  filter_upwards [low,eventually_ge_atTop 1] with k l hk
  have g := h.bound loop hk
  have ex : ∃ N, Graph.Universal S G k N := ⟨_,g⟩
  exact ⟨Nat.find ex,Nat.isLeast_find ex,l _ (Nat.find_spec ex),Nat.find_min' ex g⟩

theorem infinite_rank_linear (loop : ∀ x, ¬ G x x) (h : ∀ d, ¬ Unique S G d) : Linear S G :=
  (persistent_all.mpr h).core.linear loop

theorem HubCore.subpower (h : HubCore S G) (loop : ∀ x, ¬ G x x)
    {ε : ℝ} (pos : 0 < ε) (M : ℝ) (hm : 0 ≤ M) :
    ∀ᶠ k : ℕ in atTop, ∃ N : ℕ, IsLeast {a | Graph.Universal S G k a} N ∧
      M*N < (k:ℝ)^(1+ε) := by
  have tend : Tendsto (fun k : ℕ => (k:ℝ)^ε) atTop atTop :=
    (tendsto_rpow_atTop pos).comp tendsto_natCast_atTop_atTop
  obtain ⟨_,_,ev⟩ := h.linear loop
  filter_upwards [ev,eventually_ge_atTop 1,tend.eventually
    (eventually_gt_atTop (M*2))] with k e hk b
  obtain ⟨N,u,_,v⟩ := e
  refine ⟨N,u,?_⟩
  have up := mul_le_mul_of_nonneg_left (show (N:ℝ) ≤ 2*k by exact_mod_cast v) hm
  rw [Real.rpow_add (by positivity : 0 < (k:ℝ)), Real.rpow_one]
  linarith only [up,mul_lt_mul_of_pos_left b (by positivity : 0 < (k:ℝ))]

end Rainbow.PruneRank

namespace Rainbow.PruneRank
variable {W : Type*} {S : Finset W} {G : W → W → Prop} {x y z : W}

noncomputable def testCore [DecidableEq W] (S : Finset W) (G : W → W → Prop) [DecidableRel G] : Bool :=
  decide (∃ A ∈ S.powerset, A.Nonempty ∧ ∀ x ∈ A, Compute.hub S G x = true ∧
    ∃ y ∈ A, ∃ z ∈ A, y ≠ z ∧ G x y ∧ G x z)

theorem testCore_iff [DecidableEq W] [DecidableRel G] : testCore S G = true ↔ HubCore S G := by
  simp only [testCore,decide_eq_true_eq,mem_powerset,Compute.hub_iff]
  exact ⟨fun ⟨A,_,h⟩ => ⟨A,h⟩,fun ⟨A,m,p⟩ => ⟨A,fun _ a => (p _ a).1.1,m,p⟩⟩

/-- In particular the three-hub triangle from Applications88 has linear order. -/
theorem hub_triangle (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (t : Triangle S G x y z) (hx : Hub S G x) (hy : Hub S G y) (hz : Hub S G z) :
    Persistent S G ∧ Linear S G := by
  classical
  obtain ⟨u,v,w,p,q,r⟩ := t
  have xy : Toll S G x y := ⟨hx,hy,z,u,v,w,p,q,r⟩
  have xz : Toll S G x z := ⟨hx,hz,y,u,w,v,q,p,sym _ _ r⟩
  have yx : Toll S G y x := ⟨hy,hx,z,v,u,w,sym _ _ p,r,q⟩
  have yz : Toll S G y z := ⟨hy,hz,x,v,w,u,r,sym _ _ p,sym _ _ q⟩
  have zx : Toll S G z x := ⟨hz,hx,y,w,u,v,sym _ _ q,sym _ _ r,p⟩
  have zy : Toll S G z y := ⟨hz,hy,x,w,v,u,sym _ _ r,sym _ _ q,sym _ _ p⟩
  have ne {i j} (h : G i j) : i ≠ j := fun e => loop _ (e ▸ h)
  have per : Persistent S G := by
    refine ⟨{x,y,z},insert_subset_iff.mpr ⟨u,insert_subset_iff.mpr ⟨v,singleton_subset_iff.mpr w⟩⟩,⟨x,by simp⟩,?_⟩
    intro a ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl|rfl
    · exact ⟨_,by simp,_,by simp,ne r,xy,xz⟩
    · exact ⟨_,by simp,_,by simp,ne q,yx,yz⟩
    exact ⟨_,by simp,_,by simp,ne p,zx,zy⟩
  exact ⟨per,per.core.linear loop⟩

/-- Three base vertices and a private triangle at each one. -/
def petals (x y : Fin 3 × Fin 3) := x ≠ y ∧ (x.1=y.1 ∨ (x.2=0 ∧ y.2=0))

theorem nine : Persistent univ petals ∧ Linear univ petals := by
  have sym : ∀ x y, petals x y → petals y x :=
    fun _ _ e => ⟨Ne.symm e.1,e.2.imp Eq.symm And.symm⟩
  have loop : ∀ x, ¬ petals x x := fun _ e => e.1 rfl
  have spoke (a b c : Fin 3) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
      Hub univ petals (a,0) := by
    refine ⟨mem_univ _,?_⟩
    rintro ⟨w,_,all⟩
    have side := all (a,1) (a,2) (by simp [Triangle,petals])
    have base := all (b,0) (c,0) (by simp [Triangle,petals,ab,ac,bc])
    rcases side with rfl|rfl <;> simp at base
  exact hub_triangle sym loop (x:=(0,0)) (y:=(1,0)) (z:=(2,0))
    (by simp [Triangle,petals]; decide) (spoke 0 1 2 (by decide) (by decide) (by decide))
    (spoke 1 2 0 (by decide) (by decide) (by decide))
    (spoke 2 0 1 (by decide) (by decide) (by decide))

end Rainbow.PruneRank

namespace Rainbow.PruneRank.Garland
variable {W : Type*} {S : Finset W} {G : W → W → Prop}
  {x y : W × Fin 5} {u : W} {m : ℕ}

/-- Each base vertex carries two private triangles, sharing only that vertex. -/
def edge (G : W → W → Prop) (x y : W × Fin 5) :=
  (x.2=0 ∧ y.2=0 ∧ G x.1 y.1) ∨
  (x.1=y.1 ∧ x.2 ≠ y.2 ∧ (x.2=0 ∨ y.2=0 ∨ (x.2.val ≤ 2 ↔ y.2.val ≤ 2)))

noncomputable def sites (S : Finset W) := S ×ˢ (univ : Finset (Fin 5))

lemma loop (g : ∀ x, ¬ G x x) (x : W × Fin 5) : ¬ edge G x x := by
  rintro (⟨_,_,a⟩|⟨_,b,_⟩)
  · exact g _ a
  exact b rfl

lemma sym (g : ∀ x y, G x y → G y x) (x y : W × Fin 5) (h : edge G x y) : edge G y x := by
  rcases h with ⟨a,b,e⟩|⟨a,b,e⟩
  · exact .inl ⟨b,a,g _ _ e⟩
  exact .inr ⟨a.symm,Ne.symm b,by omega⟩

lemma hub_iff : Hub (sites S) (edge G) x ↔ x.1 ∈ S ∧ x.2=0 := by
  rcases x with ⟨u,i⟩
  constructor
  · intro h
    have hu := (mem_product.mp h.1).1
    refine ⟨hu,?_⟩
    by_contra ne
    refine h.2 ⟨(u,0),mem_product.mpr ⟨hu,mem_univ _⟩,?_⟩
    rintro ⟨v,a⟩ ⟨w,b⟩ ⟨_,_,_,l,r,t⟩
    obtain ⟨rfl,la,lb⟩ := l.resolve_left (fun v => ne v.1)
    obtain ⟨rfl,ra,rb⟩ := r.resolve_left (fun v => ne v.1)
    rcases t with ⟨ta,_,_⟩|⟨_,ta,_⟩
    · left; exact Prod.ext rfl ta.symm
    dsimp only at ne la lb ra rb ta
    simp only [Prod.mk.injEq,true_and]
    omega
  rintro ⟨h,rfl⟩
  refine ⟨mem_product.mpr ⟨h,mem_univ _⟩,?_⟩
  rintro ⟨w,_,hit⟩
  have a := hit (u,1) (u,2) (by simp [Triangle,sites,edge,h])
  have b := hit (u,3) (u,4) (by simp [Triangle,sites,edge,h]; decide)
  rcases a with rfl|rfl <;> simp at b

theorem no_edges (free : ∀ x y z, G x y → G x z → ¬ G y z)
    (d : ℕ) (x y) : ¬ Peels (sites S) (edge G) d x y := by
  intro e
  obtain ⟨u,v,z,_,_,_,p,q,r⟩ := e.start
  have x0 := (hub_iff.mp u).2
  have y0 := (hub_iff.mp v).2
  have g := (p.resolve_right (fun h => h.2.1 (x0.trans y0.symm))).2.2
  by_cases h : z.2 = 0
  · have l := (q.resolve_right (fun a => a.2.1 (x0.trans h.symm))).2.2
    have s := (r.resolve_right (fun a => a.2.1 (y0.trans h.symm))).2.2
    exact free _ _ _ g l s
  have l := (q.resolve_left (fun a => h a.2.1)).1
  have s := (r.resolve_left (fun a => h a.2.1)).1
  have eq := l.trans s.symm
  rw [eq] at g
  exact free _ _ _ g g g

theorem core (ne : S.Nonempty)
    (two : ∀ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, y ≠ z ∧ G x y ∧ G x z) :
    HubCore (sites S) (edge G) := by
  classical
  let h := fun x : W => (x,(0:Fin 5))
  refine ⟨S.image h,ne.image h,?_⟩
  intro a ha
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,z,hz,d,l,r⟩ := two _ hx
  exact ⟨hub_iff.mpr ⟨hx,rfl⟩,h y,mem_image_of_mem h hy,h z,mem_image_of_mem h hz,
    fun e => d (congrArg Prod.fst e),.inl ⟨rfl,rfl,l⟩,.inl ⟨rfl,rfl,r⟩⟩

/-- Cycle on m vertices, with the two end indices adjacent. -/
def cycle (m : ℕ) (x y : Fin m) :=
  x.val+1=y.val ∨ y.val+1=x.val ∨ (x.val=0 ∧ y.val+1=m) ∨ (y.val=0 ∧ x.val+1=m)

theorem cycles (hm : 4 ≤ m) :
    (∀ x y, edge (cycle m) x y → edge (cycle m) y x) ∧
    (∀ x, ¬ edge (cycle m) x x) ∧
    (∀ d x y, ¬ Peels (sites univ) (edge (cycle m)) d x y) ∧
    HubCore (sites univ) (edge (cycle m)) ∧ Linear (sites univ) (edge (cycle m)) := by
  have l : ∀ x, ¬ cycle m x x := by unfold cycle; intro x; omega
  have f : ∀ x y z, cycle m x y → cycle m x z → ¬ cycle m y z := by
    unfold cycle
    intro x y z
    omega
  have h : HubCore (sites univ) (edge (cycle m)) := by
    apply core ⟨⟨0,by omega⟩,mem_univ _⟩
    intro x _
    let a : Fin m := ⟨if x.val=0 then m-1 else x.val-1,by split <;> omega⟩
    let b : Fin m := ⟨if x.val+1=m then 0 else x.val+1,by split <;> omega⟩
    exact ⟨a,mem_univ _,b,mem_univ _,by unfold a b cycle; simp only [ne_eq,Fin.mk.injEq]; split_ifs <;> omega⟩
  exact ⟨sym (by unfold cycle; intro x y; omega),loop l,no_edges f,h,h.linear (loop l)⟩

end Rainbow.PruneRank.Garland
