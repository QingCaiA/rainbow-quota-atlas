import Rainbow.Upper92
import Rainbow.Square96

/-! The extra step in the width schedule buys a monochromatic square.
The test on the last layer uses ALL edges, including bridges. -/

open Finset Filter
namespace Rainbow.Spectrum
open PruneRank Cascade Nested

variable {W V C : Type*} {S : Finset W} {G : W → W → Prop}
  {x y : W} {j : C} {c : V → V → C} {r k n b : ℕ} {f : W → V}

def FewEdges (S : Finset W) (G : W → W → Prop) :=
  ∀ x ∈ S, ∀ y ∈ S, G x y → ∀ u ∈ S, ∀ v ∈ S, G u v →
    (x=u ∧ y=v) ∨ (x=v ∧ y=u)

/-- Start with the hubs. Each subsequent step keeps only vertices
with two remaining neighbours via triangle edges. -/
noncomputable def Deep (S : Finset W) (G : W → W → Prop) (b : ℕ) : W → Prop :=
  Nat.rec (motive := fun _ => W → Prop) (Hub S G)
    (fun _ P x => P x ∧ Branch (fun u v => P v ∧ ∃ z, Triangle S G u v z) x) b

lemma deep_step : Deep S G (b+1) x ↔ Deep S G b x ∧
    Branch (fun u v => Deep S G b v ∧ ∃ z, Triangle S G u v z) x := Iff.rfl

lemma Deep.hub (p : Deep S G b x) : Hub S G x := by
  induction b with
  | zero => exact p
  | succ _ ih => exact ih (deep_step.mp p).1

noncomputable def deepSet (S : Finset W) (G : W → W → Prop) (b : ℕ) : Finset W := by
  classical
  exact S.filter (Deep S G b)

lemma mem_deep : x ∈ deepSet S G b ↔ Deep S G b x := by
  classical
  exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨h.hub.1,h⟩⟩

def Square [Fintype V] (c : V → V → C) (j : C) (r : ℕ) :=
  ∃ (Y : Finset V) (w : ℕ → ℕ) (a : V → ℕ) (q p : V → C),
    Bands c univ Y w (w (r+2)) a j q p ∧ Monotone w ∧ (∀ y ∈ Y, a y < w (2*r+1)) ∧
    ∀ u ∈ Y, ∀ v ∈ Y, u ≠ v → a u < w (r+2) → a v < w (r+2) → c u v = j

lemma slots [DecidableEq V] {Y : Finset V} {a : V → ℕ} {u v : V}
    (count : ∀ d ≤ b, (front Y a d).card = d)
    (hu : u ∈ Y) (hv : v ∈ Y) (lt : a u < b) (eq : a u = a v) : u=v := by
  let t := a u
  let D := front Y a (t+1) \ front Y a t
  have small : D.card ≤ 1 := by
    unfold D
    rw [card_sdiff (front_le (Nat.le_succ t)),count (t+1) lt,count t lt.le]
    omega
  have h (x) (hx : x ∈ Y) (e : a x = t) : x ∈ D := by simp [D,front,hx,e]
  exact card_le_one.mp small _ (h _ hu rfl) _ (h _ hv eq.symm)

theorem squareRealization (hr : 1 ≤ r) (hk : 1 ≤ k)
    (hn : (16*(r:ℝ)+18)*(k:ℝ)^exponent r ≤ n)
    (e : Fin k → ℕ) (he : (∑ i, e i) = n.choose 2) :
    ∃ (c : Fin n → Fin n → Fin k) (j : Fin k), Matches e c ∧ Square c j r := by
  obtain ⟨R,w,h,size⟩ := chooseSquareWidths r hk
  have fit : (8*r+9)*k*R ≤ n := by
    rw [mul_assoc]
    have t : (8*(r:ℝ)+9)*↑(k*R:ℕ) ≤ n := by
      linarith only [hn,mul_le_mul_of_nonneg_left size (by positivity : (0:ℝ) ≤ 8*r+9)]
    exact_mod_cast t
  obtain ⟨j,x,f,eq,pl,paid⟩ := squarePlan h hr hk fit e he
  obtain ⟨_,c,Y,a,p,q,sc,count,b,all,card,sep,_⟩ := build j le_rfl
    (fun i => le_total (w i) (w (r+2))) pl (univ : Finset (Fin n)) (by simpa using eq)
  refine ⟨c,j,⟨sc,fun i => by rw [count,paid]⟩,Y,w,a,q,p,b,h.mono,all,?_⟩
  intro u hu v hv ne lu lv
  have dist : a u ≠ a v := fun e => ne (slots
    (fun d hd => card d (hd.trans (h.mono (by omega))) (.inl hd)) hu hv lu e)
  rcases lt_or_gt_of_ne dist with l|l
  · exact (sep u hu v hv l (.inl lu)).trans (if_pos lv)
  exact (sc u v).trans ((sep v hv u hu l (.inl lv)).trans (if_pos lu))

theorem Square.lock [Fintype V] (p : Square c j r) (hr : 1 ≤ r)
    (loop : ∀ x, ¬ G x x) (inj : Set.InjOn f ↑S) (rain : Colours c S G f)
    (hx : Deep S G (r-1) x) (hy : Deep S G (r-1) y) (e : G x y) :
    c (f x) (f y) = j := by
  obtain ⟨Y,w,a,q,p,tier,mono,all,one⟩ := p
  have inside (u) (hu : Hub S G u) : f u ∈ Y := by
    by_contra out
    exact rain.clash hu _ (fun v z t => tier.out _ (mem_univ _) out _ _ (rain.blade loop inj t))
  have depth (i : ℕ) (hi : i < r) (u) (h : Deep S G i u) :
      a (f u) < w (2*r+1-i) := by
    induction i generalizing u with
    | zero => exact all _ (inside u h.hub)
    | succ i ih =>
      obtain ⟨t,v,z,ne,⟨hv,bv,tv⟩,hz,bz,tz⟩ := deep_step.mp h
      let d := 2*r+1-(i+1)
      by_contra! high
      have charge (v b) (g : Deep S G i v) (tr : Triangle S G u v b) :
          c (f u) (f v) = q (f u) := by
        have live := tier.hub _ (inside u t.hub) _ (inside v g.hub) _ (rain.blade loop inj tr)
        apply live.charge mono (d:=d) (by unfold d;omega) high
        rw [show d+1=2*r+1-i by unfold d;omega]
        exact ih (by omega) _ g
      exact ne ((rain _ t.hub.1 _ hv.hub.1 tv.2.2.2.1 _ t.hub.1 _ hz.hub.1 tz.2.2.2.1
        ((charge _ _ hv tv).trans (charge _ _ hz tz).symm)).elim
          (fun s => s.2) (fun s => s.2.trans s.1))
  have limit (u) (a1 : Deep S G (r-1) u) : a (f u) < w (r+2) := by
    rw [show r+2=2*r+1-(r-1) by omega]
    exact depth _ (by omega) _ a1
  exact one _ (inside _ hx.hub) _ (inside _ hy.hub)
    (fun t => loop x ((inj hx.hub.1 hy.hub.1 t).symm ▸ e)) (limit _ hx) (limit _ hy)

theorem Square.sparse [Fintype V] (p : Square c j r) (hr : 1 ≤ r)
    (loop : ∀ x, ¬ G x x) (cp : Graph.Copy c S G) : FewEdges (deepSet S G (r-1)) G := by
  obtain ⟨f,inj,rain⟩ := cp
  simp only [FewEdges,mem_deep]
  intro u hu v hv e x hx y hy a
  exact rain _ hu.hub.1 _ hv.hub.1 e _ hx.hub.1 _ hy.hub.1 a
    ((p.lock hr loop inj rain hu hv e).trans (p.lock hr loop inj rain hx hy a).symm)

theorem upper (hr : 1 ≤ r) (loop : ∀ x, ¬ G x x) (bad : ¬ FewEdges (deepSet S G (r-1)) G)
    (hk : 1 ≤ k) :
    ∃ N : ℕ, IsLeast {a | Graph.Universal S G k a} N ∧
      (N:ℝ) ≤ (16*(r:ℝ)+19)*(k:ℝ)^(1 + 1 / (2*(r:ℝ)+2)) := by
  classical
  let z := (16*(r:ℝ)+18)*(k:ℝ)^exponent r
  have g : Graph.Universal S G k ⌈z⌉₊ := by
    intro n hn e he
    obtain ⟨c,j,p,b⟩ := squareRealization hr hk ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn)) e he
    exact ⟨c,p.1,p.2,fun cp => bad (b.sparse hr loop cp)⟩
  have ex : ∃ a, Graph.Universal S G k a := ⟨_,g⟩
  refine ⟨Nat.find ex,Nat.isLeast_find ex,?_⟩
  have one : 1 ≤ (k:ℝ)^exponent r :=
    Real.one_le_rpow (by exact_mod_cast hk) (by unfold exponent;positivity)
  have h : (Nat.find ex : ℝ) ≤ ↑⌈z⌉₊ := Nat.cast_le.mpr (Nat.find_min' ex g)
  have t := Nat.ceil_lt_add_one (by unfold z;positivity : 0 ≤ z)
  change _ ≤ (16*(r:ℝ)+19)*(k:ℝ)^exponent r
  unfold z at h t
  linarith only [one,h,t]

end Rainbow.Spectrum
