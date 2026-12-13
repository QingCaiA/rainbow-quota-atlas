import Rainbow.Lock96

/-! Keep the order on the inner stars. At each level, first use
triangle edges, then close under arbitrary paths through hubs. -/
open Finset Filter
namespace Rainbow.Substitution
open PruneRank Cascade Nested Spectrum

variable {W V C : Type*} {S T : Finset W} {G : W → W → Prop}
  {x y : W} {r k n i : ℕ}

def Supported (S : Finset W) (G : W → W → Prop) (P : W → Prop) (T : Finset W) :=
  ∀ u ∈ T, Hub S G u ∧
    (P u ∨ ∃ v ∈ T, ∃ z ∈ T, v ≠ z ∧ G u v ∧ G u z)

def Fork (S : Finset W) (G : W → W → Prop) (P : W → Prop) (u : W) :=
  Branch (fun a b => P b ∧ ∃ z, Triangle S G a b z) u

noncomputable def level (S : Finset W) (G : W → W → Prop) (i : ℕ) : W → Prop :=
  Nat.rec (motive := fun _ => W → Prop) (Hub S G)
    (fun _ P u => ∃ T, u ∈ T ∧ Supported S G (Fork S G P) T) i

lemma unfold_level : level S G (i+1) x ↔
    ∃ T, x ∈ T ∧ Supported S G (Fork S G (level S G i)) T := Iff.rfl

lemma isHub (h : level S G i x) : Hub S G x := by
  cases i with
  | zero => exact h
  | succ _ =>
    obtain ⟨_,hx,t⟩ := unfold_level.mp h
    exact (t _ hx).1

lemma ofDeep (h : Deep S G i x) : level S G i x := by
  induction i generalizing x with
  | zero => exact h
  | succ i ih =>
    classical
    obtain ⟨_,v,z,ne,⟨hv,a⟩,hz,b⟩ := deep_step.mp h
    refine unfold_level.mpr ⟨{x},mem_singleton_self _,?_⟩
    intro u hu
    rw [mem_singleton.mp hu]
    exact ⟨h.hub,.inl ⟨v,z,ne,⟨ih hv,a⟩,ih hz,b⟩⟩

lemma close (h : Supported S G (Deep S G i) T) (hx : x ∈ T) : level S G i x := by
  cases i with
  | zero => exact (h _ hx).1
  | succ i =>
    refine unfold_level.mpr ⟨T,hx,?_⟩
    intro u hu
    refine ⟨(h _ hu).1,((h _ hu).2).imp_left ?_⟩
    intro d
    obtain ⟨_,v,z,ne,⟨hv,a⟩,hz,b⟩ := deep_step.mp d
    exact ⟨v,z,ne,⟨ofDeep hv,a⟩,ofDeep hz,b⟩

def Conflict (S : Finset W) (G : W → W → Prop) (r : ℕ) :=
  ∃ T, (∀ u ∈ T, level S G (r-1) u) ∧ ¬ FewEdges T G

def OrderedSquare [Fintype V] (c : V → V → C) (j : C) (r : ℕ) :=
  ∃ (Y : Finset V) (w : ℕ → ℕ) (a : V → ℕ) (q p : V → C),
    Bands c univ Y w (w (r+2)) a j q p ∧ Monotone w ∧ (∀ y ∈ Y, a y < w (2*r+1)) ∧
    Set.InjOn a ↑Y ∧ ∀ u ∈ Y, ∀ v ∈ Y, a v < a u →
      c u v = if a u < w (r+2) then j else q u

theorem ordered (hr : 1 ≤ r) (hk : 1 ≤ k)
    (hn : (16*(r:ℝ)+18)*(k:ℝ)^exponent r ≤ n)
    (e : Fin k → ℕ) (he : (∑ l, e l) = n.choose 2) :
    ∃ (c : Fin n → Fin n → Fin k) (j : Fin k), Matches e c ∧ OrderedSquare c j r := by
  obtain ⟨R,w,h,size⟩ := chooseSquareWidths r hk
  have fit : (8*r+9)*k*R ≤ n := by
    rw [mul_assoc]
    have t : (8*(r:ℝ)+9)*↑(k*R:ℕ) ≤ n := by
      linarith only [hn,mul_le_mul_of_nonneg_left size (by positivity : (0:ℝ) ≤ 8*r+9)]
    exact_mod_cast t
  obtain ⟨j,x,f,eq,pl,paid⟩ := squarePlan h hr hk fit e he
  obtain ⟨_,c,Y,a,p,q,sc,count,b,all,card,sep,_⟩ := build j le_rfl
    (fun i => le_total (w i) (w (r+2))) pl (univ : Finset (Fin n)) (by simpa using eq)
  refine ⟨c,j,⟨sc,fun i => by rw [count,paid]⟩,Y,w,a,q,p,b,h.mono,all,?_,?_⟩
  · intro u hu v hv same
    exact slots (fun d hd => card d hd (le_total ..)) hu hv (all _ hu) same
  intro u hu v hv l
  exact (sc ..).trans (sep _ hv _ hu l ((le_total (a u) (w (r+2))).imp_left (l.trans_le ·)))

set_option maxHeartbeats 1100000 in
theorem ripple [Fintype V] {c : V → V → C} {j : C} (p : OrderedSquare c j r)
    (sym : ∀ x y, c x y = c y x) (hr : 1 ≤ r) (loop : ∀ x, ¬ G x x)
    (bad : Conflict S G r) : ¬ Graph.Copy c S G := by
  obtain ⟨Y,w,a,q,_,tier,mono,all,uniq,star⟩ := p
  rintro ⟨f,inj,col⟩
  have rain : Colours c S G f := col
  have inside (u) (hu : Hub S G u) : f u ∈ Y := by
    by_contra out
    exact rain.clash hu _ (fun v z t => tier.out _ (mem_univ _) out _ _ (rain.blade loop inj t))
  have diff {u v z} (hu : Hub S G u) (hv : Hub S G v) (hz : Hub S G z)
      (ne : v ≠ z) (uv : G u v) (uz : G u z) : c (f u) (f v) ≠ c (f u) (f z) := by
    intro e
    exact ne ((rain _ hu.1 _ hv.1 uv _ hu.1 _ hz.1 uz e).elim
      (fun t => t.2) (fun t => t.2.trans t.1))
  have lt {u v} (hu : Hub S G u) (hv : Hub S G v) (e : G u v)
      (le : a (f v) ≤ a (f u)) : a (f v) < a (f u) :=
    le.lt_of_ne fun eq => loop u ((inj hv.1 hu.1 (uniq (inside _ hv) (inside _ hu) eq)) ▸ e)
  have depth (b : ℕ) (hb : b < r) (u) (h : level S G b u) :
      a (f u) < w (2*r+1-b) := by
    induction b generalizing u with
    | zero => exact all _ (inside u (isHub h))
    | succ b ih =>
      obtain ⟨T,hu,s⟩ := unfold_level.mp h
      obtain ⟨x,hx,top⟩ := exists_max_image T (fun v => a (f v)) ⟨_,hu⟩
      apply lt_of_le_of_lt (top u hu)
      obtain ⟨hub,sup⟩ := s _ hx
      rcases sup with ⟨v,z,ne,⟨hv,bv,tv⟩,hz,bz,tz⟩|⟨v,hv,z,hz,ne,e,g⟩
      · let d := 2*r+1-(b+1)
        by_contra! high
        have charge (v t) (l : level S G b v) (tr : Triangle S G x v t) :
            c (f x) (f v) = q (f x) := by
          have live := tier.hub _ (inside _ hub) _ (inside _ (isHub l)) _ (rain.blade loop inj tr)
          apply live.charge mono (d:=d) (by unfold d;omega) high
          rw [show d+1=2*r+1-b by unfold d;omega]
          exact ih (by omega) _ l
        exact diff hub (isHub hv) (isHub hz) ne tv.2.2.2.1 tz.2.2.2.1
          ((charge _ _ hv tv).trans (charge _ _ hz tz).symm)
      have peak (y) (hy : y ∈ T) (xy : G x y) :=
        star _ (inside _ hub) _ (inside _ (s _ hy).1) (lt hub (s _ hy).1 xy (top _ hy))
      exact (diff hub (s _ hv).1 (s _ hz).1 ne e g ((peak _ hv e).trans (peak _ hz g).symm)).elim
  obtain ⟨T,live,two⟩ := bad
  have fixed (u v) (hu : u ∈ T) (hv : v ∈ T) (e : G u v) : c (f u) (f v) = j := by
    have a1 := isHub (live _ hu)
    have a2 := isHub (live _ hv)
    have small (x) (hx : x ∈ T) : a (f x) < w (r+2) := by
      rw [show r+2=2*r+1-(r-1) by omega]
      exact depth _ (by omega) _ (live _ hx)
    rcases le_total (a (f v)) (a (f u)) with l|l
    · exact (star _ (inside _ a1) _ (inside _ a2) (lt a1 a2 e l)).trans (if_pos (small _ hu))
    have strict : a (f u) < a (f v) := l.lt_of_ne fun eq =>
      loop v ((inj a1.1 a2.1 (uniq (inside _ a1) (inside _ a2) eq)) ▸ e)
    exact (sym ..).trans ((star _ (inside _ a2) _ (inside _ a1) strict).trans (if_pos (small _ hv)))
  apply two
  intro u hu v hv e x hx y hy g
  exact rain _ (isHub (live _ hu)).1 _ (isHub (live _ hv)).1 e
    _ (isHub (live _ hx)).1 _ (isHub (live _ hy)).1 g
    ((fixed _ _ hu hv e).trans (fixed _ _ hx hy g).symm)

theorem upper (hr : 1 ≤ r) (loop : ∀ x, ¬ G x x) (bad : Conflict S G r) (hk : 1 ≤ k) :
    ∃ N : ℕ, IsLeast {z | Graph.Universal S G k z} N ∧ (N:ℝ) ≤ (16*(r:ℝ)+19)*(k:ℝ)^exponent r := by
  classical
  let z := (16*(r:ℝ)+18)*(k:ℝ)^exponent r
  have g : Graph.Universal S G k ⌈z⌉₊ := by
    intro n hn e he
    obtain ⟨c,j,p,b⟩ := ordered hr hk ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn)) e he
    exact ⟨c,p.1,p.2,ripple b p.1 hr loop bad⟩
  have ex : ∃ a, Graph.Universal S G k a := ⟨_,g⟩
  refine ⟨Nat.find ex,Nat.isLeast_find ex,?_⟩
  have one : 1 ≤ (k:ℝ)^exponent r :=
    Real.one_le_rpow (by exact_mod_cast hk) (by unfold exponent;positivity)
  have h : (Nat.find ex : ℝ) ≤ ↑⌈z⌉₊ := Nat.cast_le.mpr (Nat.find_min' ex g)
  have t := Nat.ceil_lt_add_one (by unfold z;positivity : 0 ≤ z)
  unfold z at h t
  linarith only [one,h,t]

end Rainbow.Substitution
