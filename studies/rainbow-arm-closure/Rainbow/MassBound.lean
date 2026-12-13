import Rainbow.Row
import Rainbow.Local
import Rainbow.Cross
import Rainbow.Finish
import Rainbow.Bands
import Rainbow.Prune

/-! The local and global estimates use the same partition. -/
open Finset
namespace Rainbow.Layer
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T X Y : Finset V} {B : Finset C} {b A q L : ℕ}
  {c : V → V → C} {D : V → Finset C} {v u w : V} {U : V → Finset V}
  {z : V → ℕ}

noncomputable def baseCost (q : ℕ) := 2*q + q*(1+2*(2*q)^2) + 2*(2*q)*(2*q) + 2*q*(2*q)
noncomputable def both (q : ℕ) := 2*(rowRate q + 2*q*(2*q))
noncomputable def residual (q : ℕ) := 16*both q + 16*(2*q + 6*q*(2*q)^2)
noncomputable def discarded (q : ℕ) := (100*q)^2*2*screenRate q

variable {J : Finset ℕ} {X' : ℕ → Finset V}

theorem reduced (F : Links c S B D b A q U z)
    (parts : ∀ L ∈ J, 100*q^2*b ≤ L ∧ X' L ⊆ S ∧
      ∀ v ∈ X' L, L ≤ height c S D v ∧ height c S D v < 2*L)
    (cover : ∀ f : V → ℕ, (∀ v ∈ S, height c S D v < 100*q^2*b → f v = 0) →
      (∑ L ∈ J, ∑ v ∈ X' L, f v) = ∑ v ∈ S, f v)
    (disj : ∀ f : V → ℕ, (∑ L ∈ J, ∑ v ∈ X' L, f v) ≤ ∑ v ∈ S, f v) :
    (∑ v ∈ S, z v) ≤ (2*baseCost q+1)*b^2 + (J.card+1)*residual q*A := by
  let Z := ∑ v ∈ S, z v
  let P := fun u => spill c S D b u ∪ (W c S D u \ nbr c S B u)
  have globalRows (L) (h : L ∈ J) (w) (hw : w ∈ S) :
      (∑ v ∈ (X' L).filter (fun v => w ≠ v ∧ c w v ∉ D w ∪ B), z v) ≤
        rowRate q*A + charge S (X' L) U P w := by
    obtain ⟨d,t,a⟩ := parts L h
    exact F.band_row hw (F.floor_bound.trans d) t a P
      (fun _ p => mem_union_left _ p) (fun _ p => Or.inr (mem_union_right _ p))
  have localRows (L) (h : L ∈ J) (w) (hw : w ∈ X' L) :
      (∑ v ∈ (X' L).filter (fun v => w ≠ v ∧ c w v ∉ D w ∪ B), z v) ≤
        rowRate q*A + charge S (X' L) U (spill c S D b) w := by
    obtain ⟨d,t,a⟩ := parts L h
    exact F.band_row (t hw) (F.floor_bound.trans d) t a _ (fun _ p => p)
      (fun _ _ => Or.inl (a w hw).2.le)
  have R := cross_square F cover disj globalRows (show (∑ v ∈ S, z v) = Z from rfl)
  have sp := finish (R := baseCost q) (T := (J.card+1)*both q) (p := J.card)
    F.caps F.lists (fun _ hw => F.size hw) (fun u _ => F.cap_all u)
    (show (∑ v ∈ S, z v) = Z from rfl) (F.total Subset.rfl) F.order
  have a : 2*(J.card*rowRate q+2*q*(2*q)) ≤ (J.card+1)*both q := by
    unfold both
    linarith only [Nat.zero_le (rowRate q),Nat.zero_le (J.card*q*q)]
  have r := sp (R.trans (Nat.add_le_add_right (Nat.add_le_add_left
    (Nat.mul_le_mul_right Z (Nat.mul_le_mul_right A a)) _) _)) (by
      intro u _
      have sub := visible_sub c S B D u
      exact (local_square F sub (fun l h => (parts l h).2.1) cover disj localRows).trans
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_right (both q) (Nat.le_succ J.card)))) _))
  apply r.trans
  unfold residual
  linarith only [Nat.zero_le (A*q),Nat.zero_le (A*q^3)]

private lemma loss_sum (H : Caps c S B b A) (G : Lists c S q D b) (hq : 12 ≤ q)
    (parts : ∀ L ∈ J, 100*q^2*b ≤ L ∧ X' L ⊆ S ∧
      ∀ v ∈ X' L, L ≤ height c S D v ∧ height c S D v < 2*L)
    (f : V → ℕ) (hf : ∀ v ∈ S, height c S D v * f v ≤ screenRate q*A) :
    (∑ L ∈ J, ∑ v ∈ X' L, f v) ≤ J.card*discarded q*A := by
  rw [mul_assoc,← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro L h
  obtain ⟨d,t,a⟩ := parts L h
  have bp := H.pos
  have l : b ≤ L := (Nat.le_mul_of_pos_left _ (by positivity : 0 < 100*q^2)).trans d
  have k := low_card H G hq t (show b ≤ 2*L by omega) (fun v hv => (a v hv).2.le)
  apply Nat.le_of_mul_le_mul_left _ (bp.trans l)
  have z := sum_le_sum (s := X' L) (fun v hv =>
    (Nat.mul_le_mul_right (f v) (a v hv).1).trans (hf v (t hv)))
  rw [← mul_sum,sum_const,smul_eq_mul] at z
  unfold discarded
  linarith only [z,Nat.mul_le_mul_right (screenRate q*A) k]

noncomputable def quadratic (q : ℕ) := pruneRate q + 2*(2*baseCost q+1)
noncomputable def logarithmic (q : ℕ) := 10*(residual q + discarded q)

private lemma real_bound {p n r s e f a d : ℕ}
    (mass : a ≤ r*b^2 + 2*d + 2*f)
    (hd : d ≤ (2*s+1)*b^2 + (p+1)*e*A)
    (hf : f ≤ p*q*A) (hp : (p:ℝ) ≤ 4*(1+Real.log n)) :
    (a:ℝ) ≤ ((r+2*(2*s+1) : ℕ):ℝ)*b^2 + ((10*(e+q) : ℕ):ℝ)*A*(1+Real.log n) := by
  have hn : 0 ≤ Real.log n := by
    by_cases h : n = 0
    · simp [h]
    exact Real.log_nonneg (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr h))
  have t : a ≤ (r+2*(2*s+1))*b^2 + 2*(p+1)*(e+q)*A := by
    linarith only [mass,hd,hf,Nat.zero_le (q*A)]
  have u : (a:ℝ) ≤ ((r+2*(2*s+1):ℕ):ℝ)*b^2 + 2*((p:ℝ)+1)*(e+q)*A := by exact_mod_cast t
  apply u.trans
  apply add_le_add le_rfl
  push_cast
  have z : 2*((p:ℝ)+1) ≤ 10*(1+Real.log n) := by linarith
  linarith only [mul_le_mul_of_nonneg_right z (by positivity : (0:ℝ) ≤ ((e:ℝ)+q)*A)]

/-- A bounded colour list may fail to meet rainbow triangles at a centre
when both of their other vertices are exceptional there. The cost of these
exceptions enters the quadratic term independently of the number of bands. -/
theorem lists_mass (H : Caps c S B b A) (G : Lists c S q D b) (hq : 12 ≤ q)
    (ha : b ≤ A) {a : ℕ} (tiny : ∀ i ∈ B, mass c S {i} ≤ 2*a)
    (hn : S.card ≤ b^2) (ns : S.card^2*a ≤ b^4)
    (lim : ∀ w ∈ S, ∀ i ∉ D w, (nbr c S {i} w).card ≤ (4*q+8)*b) :
    (mass c S B : ℝ) ≤ (quadratic q : ℝ)*b^2 +
      (logarithmic q : ℝ)*A*(1+Real.log S.card) := by
  obtain ⟨U,f,edge,low,key,fl,fp,paid⟩ := prune H G hq ha tiny hn ns
  let z := fun v => (U v).card
  have F : Links c S B D b A q U z := ⟨H,G,hq,ha,lim,edge,low,key,fun _ => rfl⟩
  obtain ⟨J,X,len,parts,cover,disj⟩ := bands S (height c S D) (100*q^2*b)
    (H.pos.trans F.floor_bound) (fun v _ => height_le c S D v)
  have fs := loss_sum H G hq parts f fp
  rw [cover f fl] at fs
  exact real_bound paid (reduced F parts cover disj) fs len

end Rainbow.Layer
