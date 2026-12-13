import Rainbow.Depth92
import Rainbow.Trim
import Rainbow.Widths

/-!
A single realization of the ordered quotas charges the same colour to every
surviving edge of every globally rainbow graph. The spoke argument follows
Triangle88. Width selection, payment and layer construction follow Cascade.
-/

open Finset Filter
namespace Rainbow.PruneRank
open ChainRate Cascade Nested
variable {W V C : Type*} {S : Finset W} {G : W → W → Prop}
  {c : V → V → C} {j : C} {m k n r : ℕ} {f : W → V} {x y : W}

def Colours (c : V → V → C) (S : Finset W) (G : W → W → Prop) (f : W → V) :=
  ∀ x ∈ S, ∀ y ∈ S, G x y → ∀ u ∈ S, ∀ v ∈ S, G u v →
    c (f x) (f y) = c (f u) (f v) → (x=u ∧ y=v) ∨ (x=v ∧ y=u)

lemma Colours.blade [Fintype V] (e : Colours c S G f) (loop : ∀ x, ¬ G x x)
    (i : Set.InjOn f ↑S) {x y z} (t : Triangle S G x y z) :
    Blade c univ (f x) (f y,f z) := by
  obtain ⟨a,b,d,xy,xz,yz⟩ := t
  have ne {u v} (g : G u v) : u ≠ v := fun q => loop _ (q ▸ g)
  have h := ne xy
  have l := ne xz
  have k := ne yz
  exact ⟨mem_univ _,mem_univ _,fun q => h (i a b q),fun q => l (i a d q),fun q => k (i b d q),
    fun q => (e _ a _ b xy _ a _ d xz q).elim (fun u => k u.2) (fun u => l u.1),
    fun q => (e _ a _ b xy _ b _ d yz q).elim (fun u => h u.1) (fun u => l u.1),
    fun q => (e _ a _ d xz _ b _ d yz q).elim (fun u => h u.1) (fun u => l u.1)⟩

lemma Colours.clash (e : Colours c S G f) (hx : Hub S G x) (j : C)
    (one : ∀ y z, Triangle S G x y z → c (f x) (f y) = j ∨ c (f x) (f z) = j) : False := by
  apply hx.2
  by_cases ex : ∃ w ∈ S, G x w ∧ c (f x) (f w) = j
  · obtain ⟨w,hw,g,q⟩ := ex
    have only (y) (hy : y ∈ S) (a : G x y) (u : c (f x) (f y) = j) : w=y :=
      (e _ hx.1 _ hw g _ hx.1 _ hy a (q.trans u.symm)).elim (fun h => h.2)
        (fun h => h.2.trans h.1)
    exact ⟨w,hw,fun y z t => (one y z t).imp (only y t.2.1 t.2.2.2.1)
      (only z t.2.2.1 t.2.2.2.2.1)⟩
  refine ⟨x,hx.1,?_⟩
  intro y z t
  exact ((one y z t).elim (fun q => ex ⟨y,t.2.1,t.2.2.2.1,q⟩)
    (fun q => ex ⟨z,t.2.2.1,t.2.2.2.2.1,q⟩)).elim

def Central (r : ℕ) (c : V → V → C) (j : C) :=
  ∀ m, 2*r-1 ≤ m → ∀ f : ℕ → V, Set.InjOn f ↑(range (2*m+1)) →
    Colours c (range (2*m+1)) (loose m) f → c (f (2*(r-1))) (f (2*r)) = j

def Packed [Fintype V] (r : ℕ) (c : V → V → C) (j : C) :=
  ∃ (Y : Finset V) (w : ℕ → ℕ) (a : V → ℕ) (q p : V → C),
    Bands c univ Y w (w (r+2)) a j q p ∧ Monotone w ∧ ∀ y ∈ Y, a y < w (2*r)

theorem Packed.lock [Fintype V] (h : Packed r c j) (hr : 2 ≤ r)
    (loop : ∀ x, ¬ G x x) (i : Set.InjOn f ↑S) (e : Colours c S G f)
    (pay : Peels S G (r-2) x y) : c (f x) (f y) = j := by
  obtain ⟨Y,w,a,q,p,tier,mono,all⟩ := h
  have hub (x) (hx : Hub S G x) : f x ∈ Y := by
    by_contra out
    have one (y z) (t : Triangle S G x y z) := tier.out _ (mem_univ _) out _ _ (e.blade loop i t)
    exact e.clash hx _ one
  have live (u v) (l : Toll S G u v) :
      Live w (w (r+2)) a j q (f u) (f v) (c (f u) (f v)) := by
    obtain ⟨hu,hv,z,t⟩ := l
    exact tier.hub _ (hub _ hu) _ (hub _ hv) _ (e.blade loop i t)
  have depth (b : ℕ) (hb : b+2 ≤ r) (u v) (l : Peels S G b u v) :
      a (f u) < w (2*r-b) ∧ a (f v) < w (2*r-b) := by
    induction b generalizing u v with
    | zero => exact ⟨all _ (hub _ l.start.1),all _ (hub _ l.start.2.1)⟩
    | succ b ih =>
      have side (x) (hx : Branch (Peels S G b) x) : a (f x) < w (2*r-(b+1)) := by
        obtain ⟨y,z,ne,s,t⟩ := hx
        have sy := (ih (by omega) _ _ s).2
        have tz := (ih (by omega) _ _ t).2
        rw [show 2*r-b=2*r-(b+1)+1 by omega] at sy tz
        by_contra! high
        have lo : r+2 ≤ 2*r-(b+1) := by omega
        have eq := ((live _ _ s.start).charge mono lo high sy).trans
          ((live _ _ t.start).charge mono lo high tz).symm
        exact ne ((e _ s.start.1.1 _ s.start.2.1.1 s.edge _ t.start.1.1 _ t.start.2.1.1
          t.edge eq).elim (fun a => a.2) (fun a => a.2.trans a.1))
      exact ⟨side _ (step.mp l).2.1,side _ (step.mp l).2.2⟩
  have pair := depth (r-2) (by omega) x y pay
  rw [show 2*r-(r-2)=r+2 by omega] at pair
  exact (live _ _ pay.start).locked pair.1 pair.2

theorem Packed.central [Fintype V] (h : Packed r c j) (hr : 2 ≤ r) : Central r c j := by
  intro m hm f inj e
  exact h.lock hr (fun _ l => l.1 rfl) inj e (center hr hm)

theorem Packed.unique [Fintype V] (h : Packed r c j) (hr : 2 ≤ r)
    (loop : ∀ x, ¬ G x x) (cp : Graph.Copy c S G) : Unique S G (r-2) := by
  obtain ⟨f,inj,e⟩ := cp
  intro x y z w a b
  exact e _ a.start.1.1 _ a.start.2.1.1 a.edge _ b.start.1.1 _ b.start.2.1.1 b.edge
    ((h.lock hr loop inj e a).trans (h.lock hr loop inj e b).symm)

/-- Expose the paid realization independently of the target. -/
theorem realize (hr : 2 ≤ r) (hk : 1 ≤ k)
    (hn : (16*(r:ℝ)+10)*(k:ℝ)^power r ≤ n)
    (e : Fin k → ℕ) (he : (∑ i, e i) = n.choose 2) :
    ∃ (c : Fin n → Fin n → Fin k) (j : Fin k), Matches e c ∧ Packed r c j := by
  obtain ⟨R,w,h,size⟩ := chooseWidths r hk
  have fit : (8*r+5)*k*R ≤ n := by
    rw [mul_assoc]
    have t : (8*(r:ℝ)+5)*↑(k*R:ℕ) ≤ n := by
      linarith only [hn,mul_le_mul_of_nonneg_left size (by positivity : (0:ℝ) ≤ 8*r+5)]
    exact_mod_cast t
  obtain ⟨j,x,f,eq,pl,paid⟩ := allocate h hr hk fit e he
  have gap (i) : w i ≤ w (r+1) ∨ w (r+2) ≤ w i :=
    (le_or_gt i (r+1)).imp (fun l => h.mono l) (fun b => h.mono (by omega))
  obtain ⟨_,c,Y,a,p,q,sc,count,b,all,_⟩ := build j (h.mono (by omega)) gap pl
    (univ : Finset (Fin n)) (by simpa using eq)
  exact ⟨c,j,⟨sc,fun i => by rw [count,paid]⟩,Y,w,a,q,p,b,h.mono,all⟩

theorem upper_if (hr : 2 ≤ r)
    (block : ∀ {n k : ℕ} (c : Fin n → Fin n → Fin k) (j : Fin k),
      Packed r c j → ¬ Graph.Copy c S G) (hk : 1 ≤ k) :
    ∃ N : ℕ, IsLeast {a | Graph.Universal S G k a} N ∧
      (N:ℝ) ≤ (16*(r:ℝ)+11)*(k:ℝ)^(1 + 1 / (2*(r:ℝ)+1)) := by
  classical
  let z := (16*(r:ℝ)+10)*(k:ℝ)^power r
  have g : Graph.Universal S G k ⌈z⌉₊ := by
    intro n hn e he
    obtain ⟨c,j,p,b⟩ := realize hr hk ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn)) e he
    exact ⟨c,p.1,p.2,block c j b⟩
  have ex : ∃ a, Graph.Universal S G k a := ⟨_,g⟩
  refine ⟨Nat.find ex,Nat.isLeast_find ex,?_⟩
  have one : 1 ≤ (k:ℝ)^power r :=
    Real.one_le_rpow (by exact_mod_cast hk) (by unfold power;positivity)
  have h : (Nat.find ex : ℝ) ≤ ↑⌈z⌉₊ := Nat.cast_le.mpr (Nat.find_min' ex g)
  have t := Nat.ceil_lt_add_one (by unfold z;positivity : 0 ≤ z)
  change _ ≤ (16*(r:ℝ)+11)*(k:ℝ)^power r
  unfold z at h t
  linarith only [one,h,t]

theorem upper_of (hr : 2 ≤ r)
    (block : ∀ {n k : ℕ} (c : Fin n → Fin n → Fin k) (j : Fin k),
      Central r c j → ¬ Graph.Copy c S G) (hk : 1 ≤ k) :
    ∃ N : ℕ, IsLeast {a | Graph.Universal S G k a} N ∧
      (N:ℝ) ≤ (16*(r:ℝ)+11)*(k:ℝ)^(1 + 1 / (2*(r:ℝ)+1)) :=
  upper_if hr (fun c j p => block c j (p.central hr)) hk

theorem upper (hr : 2 ≤ r) (loop : ∀ x, ¬ G x x)
    (bad : ¬ Unique S G (r-2)) (hk : 1 ≤ k) :
    ∃ N : ℕ, IsLeast {a | Graph.Universal S G k a} N ∧
      (N:ℝ) ≤ (16*(r:ℝ)+11)*(k:ℝ)^(1 + 1 / (2*(r:ℝ)+1)) :=
  upper_if hr (fun _ _ p h => bad (p.unique hr loop h)) hk

end Rainbow.PruneRank
