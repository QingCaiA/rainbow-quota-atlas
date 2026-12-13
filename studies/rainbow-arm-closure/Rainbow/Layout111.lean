import Rainbow.Rays111

/-! The odd construction orders positions above the inner block only.
Ties within the unpaid band are never resolved. -/
open Finset
namespace Rainbow.ArmClosure
open Ranks PruneRank Cascade Spectrum
variable {W V C : Type*} {X : Finset W} {G : W → W → Prop}
  {r d n k s t : ℕ} {w : ℕ → ℕ} {j : C} {Y : Finset V} {a : V → ℕ} {x y : V}
  {c : V → V → C} {q p : V → C} {square : Prop}

/-- Uniqueness only for slots above the cutoff. -/
lemma outer (card : ∀ z ≤ t, s ≤ z → (front Y a z).card = z)
    (hx : x ∈ Y) (hy : y ∈ Y) (lo : s ≤ a x) (hi : a x < t)
    (eq : a x = a y) : x=y := by
  classical
  let D := front Y a (a x+1) \ front Y a (a x)
  have one : D.card ≤ 1 := by
    unfold D
    rw [card_sdiff (front_le (Nat.le_succ _)),card _ hi (by omega),card _ hi.le lo]
    omega
  exact card_le_one.mp one _ (by simp [D,front,hx]) _ (by simp [D,front,hy,eq])

set_option maxHeartbeats 900000 in
theorem visible [Fintype V] (loop : ∀ u, ¬G u u)
    (sym : ∀ x y, c x y = c y x)
    (bands : Bands c univ Y w (w (r+2)) a j q p) (mono : Monotone w)
    (bound : ∀ y ∈ Y, a y < w (r+2+d))
    (card : ∀ z ≤ w (r+2+d), z ≤ s ∨ w (r+2) ≤ z → (front Y a z).card = z)
    (star : ∀ u ∈ Y, ∀ v ∈ Y, a u < a v → (a u < s ∨ w (r+2) ≤ a v) →
      c u v = if a v < w (r+2) then j else q v)
    (full : square → s=w (r+2)) (copy : Graph.Copy c X G) :
    Nonempty (Scene X G r d square C) := by
  classical
  obtain ⟨f,inj,rain⟩ := copy
  have col : Colours c X G f := rain
  have inside (u) (h : Hub X G u) : f u ∈ Y := by
    by_contra bad
    exact col.clash h _ (fun v z tri => bands.out _ (mem_univ _) bad _ _ (col.blade loop inj tri))
  have live (u v z) (hu : Hub X G u) (hv : Hub X G v) (e : Triangle X G u v z) :=
    bands.hub _ (inside _ hu) _ (inside _ hv) _ (col.blade loop inj e)
  have distinct (u v) (hu : Hub X G u) (hv : Hub X G v) (g : G u v) : f u ≠ f v :=
    fun e => loop v ((inj hu.1 hv.1 e) ▸ g)
  refine ⟨⟨fun u => a (f u),w,j,fun u => q (f u),fun u v => c (f u) (f v),
    rain,mono,fun u h => bound _ (inside _ h),?_,?_,?_⟩⟩
  · intro u v hu hv g large le
    have ne : f u ≠ f v := distinct _ _ hu hv g
    have lt : a (f v) < a (f u) := lt_of_le_of_ne le (fun eq => ne
      (outer (fun z l a => card z l (.inr a)) (inside _ hu) (inside _ hv) large
        (bound _ (inside _ hu)) eq.symm))
    exact (sym ..).trans ((star _ (inside _ hv) _ (inside _ hu) lt (.inr large)).trans
      (if_neg (not_lt_of_ge large)))
  · intro u v z hu hv tri t ht a b
    exact (live _ _ _ hu hv tri).charge mono ht a b
  intro u v hu hv g ok sm tn
  rcases ok with yes|⟨z,tri⟩
  · have eq := full yes
    subst s
    have ne : a (f u) ≠ a (f v) := fun eq => distinct _ _ hu hv g (slots
      (fun z l => card z (l.trans (mono (Nat.le_add_right _ _))) (.inl l)) (inside _ hu) (inside _ hv) sm eq)
    rcases lt_or_gt_of_ne ne with h|h
    · exact (star _ (inside _ hu) _ (inside _ hv) h (.inl sm)).trans (if_pos tn)
    exact (sym ..).trans ((star _ (inside _ hv) _ (inside _ hu) h (.inl tn)).trans (if_pos sm))
  exact (live _ _ _ hu hv tri).locked sm tn

def Deny (X : Finset W) (G : W → W → Prop) (n k : ℕ) :=
  ∀ e : Fin k → ℕ, (∑ i,e i) = n.choose 2 →
    ∃ c : Fin n → Fin n → Fin k, Matches e c ∧ ¬Graph.Copy c X G

theorem oddDeny (hr : 2 ≤ r) (sym : ∀ a b, G a b → G b a) (loop : ∀ a, ¬ G a a)
    (obs : Obstruction X G (r-2) False) (hk : 1 ≤ k)
    (hn : (16*(r:ℝ)+10)*(k:ℝ)^Cascade.power r ≤ n) : Deny X G n k := by
  intro e he
  obtain ⟨R,w,h,size⟩ := chooseWidths r hk
  have fit : (8*r+5)*k*R ≤ n := by
    rw [mul_assoc]
    have t : (8*(r:ℝ)+5)*↑(k*R:ℕ) ≤ n := by
      linarith only [hn,mul_le_mul_of_nonneg_left size (by positivity : (0:ℝ) ≤ 8*r+5)]
    exact_mod_cast t
  obtain ⟨j,x,f,eq,pl,paid⟩ := allocate h hr hk fit e he
  have gap (i) : w i ≤ w (r+1) ∨ w (r+2) ≤ w i :=
    (le_or_gt i (r+1)).imp (fun l => h.mono l) (fun b => h.mono (by omega))
  obtain ⟨_,c,Y,a,p,q,sc,count,b,all,card,sep,_⟩ := build j (h.mono (by omega)) gap pl
    (univ : Finset (Fin n)) (by simpa using eq)
  refine ⟨c,⟨sc,fun i => by rw [count,paid]⟩,?_⟩
  intro cp
  have id : r+2+(r-2)=2*r := by omega
  obtain ⟨scene⟩ := visible (d:=r-2) (square:=False) loop sc b h.mono
    (by rw [id];exact all) (by rw [id];exact card) sep False.elim cp
  exact collision sym obs scene

theorem evenDeny (hr : 1 ≤ r) (sym : ∀ a b, G a b → G b a) (loop : ∀ a, ¬ G a a)
    (obs : Obstruction X G (r-1) True) (hk : 1 ≤ k)
    (hn : (16*(r:ℝ)+18)*(k:ℝ)^Spectrum.exponent r ≤ n) : Deny X G n k := by
  intro e he
  obtain ⟨R,w,h,size⟩ := chooseSquareWidths r hk
  have fit : (8*r+9)*k*R ≤ n := by
    rw [mul_assoc]
    have t : (8*(r:ℝ)+9)*↑(k*R:ℕ) ≤ n := by
      linarith only [hn,mul_le_mul_of_nonneg_left size (by positivity : (0:ℝ) ≤ 8*r+9)]
    exact_mod_cast t
  obtain ⟨j,x,f,eq,pl,paid⟩ := squarePlan h hr hk fit e he
  obtain ⟨_,c,Y,a,p,q,sc,count,b,all,card,sep,_⟩ := build j le_rfl
    (fun i => le_total (w i) (w (r+2))) pl (univ : Finset (Fin n)) (by simpa using eq)
  refine ⟨c,⟨sc,fun i => by rw [count,paid]⟩,?_⟩
  intro cp
  have id : r+2+(r-1)=2*r+1 := by omega
  obtain ⟨scene⟩ := visible (d:=r-1) (square:=True) loop sc b h.mono
    (by rw [id];exact all) (by rw [id];exact card) sep (fun _ => rfl) cp
  exact collision sym obs scene

end Rainbow.ArmClosure
