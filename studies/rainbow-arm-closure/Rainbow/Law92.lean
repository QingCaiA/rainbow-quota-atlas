import Rainbow.Summit92
import Rainbow.Round92
import Rainbow.Pack92
import Rainbow.Labels
import Rainbow.Recursive
import Rainbow.Targets
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Finset Filter
namespace Rainbow.Ranks
open ChainRate
variable {W : Type*} {X : Finset W} {G : W → W → Prop} {r s q m k : ℕ}

/-- The exact least starting point with the quantifiers of Wu and Yan. -/
def Start (X : Finset W) (G : W → W → Prop) (k N : ℕ) :=
  IsLeast {a | Graph.Universal X G k a} N

def Law (X : Finset W) (G : W → W → Prop) (r : ℕ) :=
  ∃ D : ℕ, 0 < D ∧ ∀ᶠ k : ℕ in atTop, ∃ N : ℕ,
    Start X G k N ∧ (k:ℝ)^(1+1/(2*(r:ℝ)+1))/D < N ∧
    (N:ℝ) ≤ (16*(r:ℝ)+11)*(k:ℝ)^(1+1/(2*(r:ℝ)+1))

def Rich (c : Fin m → Fin m → Fin k) (r q : ℕ) :=
  Store c univ r (reserve r q) ∧
    ∃ n v w T P, 2*r+1 ≤ n ∧ Long.Run c univ n v w T P

theorem vector (hr : 2 ≤ r) (q : ℕ) :
    ∃ D : ℕ, 0 < D ∧ ∀ᶠ k : ℕ in atTop, ∃ n : ℕ, (k:ℝ)^(1+1/(2*(r:ℝ)+1))/D ≤ n ∧
      ∃ e : Fin k → ℕ, (∑ i, e i) = n.choose 2 ∧
        (∃ c : Fin n → Fin n → Fin k, Matches e c) ∧
        ∀ c : Fin n → Fin n → Fin k, Matches e c → Rich c r q := by
  let L := reserve r q
  have room : 6*r+1 ≤ L := by
    unfold L reserve;linarith only [Nat.zero_le q,Nat.zero_le (r*q),Nat.zero_le r]
  obtain ⟨D,p,all⟩ := stocks r (mult r L) L hr (mult_pos ..)
  refine ⟨D,p,?_⟩
  filter_upwards [all] with k step
  obtain ⟨x,px,g,e,s,can,force⟩ := step
  refine ⟨size r x,g,e,s,can,?_⟩
  rintro c ⟨sc,eq⟩
  have st := force c sc eq
  refine ⟨fun U u => arms hr px (st U u),odd hr px room ?_⟩
  simpa only [sdiff_empty] using st ∅ (by simp)

theorem transfer (hr : 2 ≤ r)
    (upper : ∀ {k : ℕ}, 1 ≤ k → ∃ N, Start X G k N ∧
      (N:ℝ) ≤ (16*(r:ℝ)+11)*(k:ℝ)^(1+1/(2*(r:ℝ)+1)))
    (q : ℕ) (embed : ∀ {n k : ℕ} {c : Fin n → Fin n → Fin k},
      (∀ x y, c x y = c y x) → Rich c r q → Graph.Copy c X G) :
    Law X G r := by
  obtain ⟨D,p,all⟩ := vector hr q
  refine ⟨D,p,?_⟩
  filter_upwards [all,eventually_ge_atTop 1] with k step hk
  obtain ⟨n,b,e,s,_,force⟩ := step
  obtain ⟨N,l,g⟩ := upper hk
  have lt : n < N := by
    by_contra! ge
    obtain ⟨c,sc,eq,no⟩ := l.1 n ge e s
    exact no (embed sc (force c ⟨sc,eq⟩))
  exact ⟨N,l,b.trans_lt (Nat.cast_lt.mpr lt),g⟩

theorem chain (hr : 2 ≤ r) (lo : 2*r ≤ m) (hi : m ≤ 2*r+1) :
    Law (range (2*m+1)) (loose m) r := by
  apply transfer hr (fun hk => Cascade.upper hr lo hk) 0
  intro n k c sc rich
  obtain ⟨_,_,_,_,_,l,p⟩ := rich.2
  exact Long.copy sc p (hi.trans l)

theorem paired_order (hr : 2 ≤ r) :
    Law (range (2*(2*r)+1)) (loose (2*r)) r ∧
    Law (range (2*(2*r+1)+1)) (loose (2*r+1)) r :=
  ⟨chain hr le_rfl (by omega),chain hr (by omega) le_rfl⟩

theorem curve (hm : 4 ≤ m) : Law (range (2*m+1)) (loose m) (m/2) :=
  chain (by omega) (by omega) (by omega)

/-- A single choice for every k; existence at all positive k is separate. -/
noncomputable def start (X : Finset W) (G : W → W → Prop) (k : ℕ) : ℕ := by
  classical
  exact if p : ∃ n, Graph.Universal X G k n then Nat.find p else 0

lemma Start.eq {N : ℕ} (g : Start X G k N) : start X G k = N := by
  classical
  have p : ∃ n, Graph.Universal X G k n := ⟨N,g.1⟩
  unfold start
  rw [dif_pos p]
  exact (Nat.isLeast_find p).unique g

lemma Law.bounds (p : Law X G r) :
    ∃ D : ℕ, 0 < D ∧ ∀ᶠ k : ℕ in atTop,
      Start X G k (start X G k) ∧ (k:ℝ)^Cascade.power r / D < start X G k ∧
      (start X G k:ℝ) ≤ (16*(r:ℝ)+11)*(k:ℝ)^Cascade.power r := by
  obtain ⟨D,g,t⟩ := p
  refine ⟨D,g,?_⟩
  filter_upwards [t] with k h
  obtain ⟨N,l,b⟩ := h
  rw [l.eq]
  exact ⟨l,b⟩

lemma powers (rs : r < s) : Cascade.power s < Cascade.power r := by
  unfold Cascade.power
  apply add_lt_add_left
  exact one_div_lt_one_div_of_lt (by positivity)
    (by linarith only [show (r:ℝ) < s by exact_mod_cast rs])

theorem Law.ratio {V : Type*} {Y : Finset V} {H : V → V → Prop}
    (p : Law X G r) (q : Law Y H s) (rs : r < s) :
    Tendsto (fun k => (start Y H k:ℝ) / start X G k) atTop (nhds 0) := by
  obtain ⟨D,d,a⟩ := p.bounds
  obtain ⟨_,_,b⟩ := q.bounds
  let C := (16*(s:ℝ)+11)*D
  have g : Tendsto (fun k : ℕ => (k:ℝ)^(Cascade.power r-Cascade.power s)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr (powers rs))).comp tendsto_natCast_atTop_atTop
  have t : Tendsto (fun k : ℕ => C/(k:ℝ)^(Cascade.power r-Cascade.power s)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop g
  apply squeeze_zero' _ _ t
  · exact Eventually.of_forall fun k => by positivity
  filter_upwards [a,b,eventually_ge_atTop 1] with k l u hk
  have kp : 0 < (k:ℝ) := by positivity
  have pos : 0 < (start X G k:ℝ) := lt_trans (by positivity) l.2.1
  rw [div_le_div_iff₀ pos (by positivity)]
  apply le_trans (mul_le_mul_of_nonneg_right u.2.2 (by positivity))
  rw [mul_assoc,← Real.rpow_add kp,add_sub_cancel]
  unfold C
  have lo := (div_lt_iff₀ (by positivity : (0:ℝ)<D)).mp l.2.1
  rw [mul_assoc,mul_comm (D:ℝ)]
  exact mul_le_mul_of_nonneg_left lo.le (by positivity)

noncomputable def g (m k : ℕ) := start (range (2*m+1)) (loose m) k

theorem exact_g (hm : 4 ≤ m) (hk : 1 ≤ k) : Start (range (2*m+1)) (loose m) k (g m k) := by
  obtain ⟨N,h,_⟩ := Cascade.upper (show 2 ≤ 2 by decide) (by omega : 2*2 ≤ m) hk
  have l : Start (range (2*m+1)) (loose m) k N := h
  unfold g;rw [l.eq];exact l

theorem spectrum (hr : 2 ≤ r) (rs : r < s) (a : 2*r ≤ m) (b : m ≤ 2*r+1)
    {l : ℕ} (lb : 2*s ≤ l) (ub : l ≤ 2*s+1) :
    Tendsto (fun k => (g l k:ℝ) / g m k) atTop (nhds 0) :=
  (chain hr a b).ratio (chain (by omega) lb ub) rs

end Rainbow.Ranks
