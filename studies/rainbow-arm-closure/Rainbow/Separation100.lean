import Rainbow.Ports100
import Rainbow.Compose100

open Finset Filter
namespace Rainbow.Substitution
open Spectrum Profile Ranks ChainRate
variable {r q t m j k : ℕ}

noncomputable def value (q r t k : ℕ) :=
  start (bundle q r t).vertices ((bundle q r t).Edge line) k

lemma oddPath (hr : 2 ≤ r) (ht : t ≤ r) :
    Exact (bundle 2 r t).vertices ((bundle 2 r t).Edge line) (2*r+1) := by
  simpa using (pathLaw (by decide : 1 ≤ 2) hr ht).2.2

lemma evenPath (hq : 3 ≤ q) (hr : 2 ≤ r) (ht : t ≤ r) :
    Exact (bundle q r t).vertices ((bundle q r t).Edge line) (2*r+2) := by
  simpa only [if_neg (show ¬ q ≤ 2 by omega)] using
    (pathLaw (show 1 ≤ q by omega) hr ht).2.2

theorem subdivide (hq : 3 ≤ q) (hr : 2 ≤ r) (ht : t ≤ r) :
    Tendsto (fun k => (value q r t k:ℝ)/value 2 r t k) atTop (nhds 0) :=
  (oddPath hr ht).ratio (evenPath hq hr ht) (by omega) (by omega)

/-- Arbitrarily many internal vertices with only two triangles per vertex. -/
theorem interpolate (hq : 3 ≤ q) (hr : 2 ≤ r) :
    Exact (bundle q r 0).vertices ((bundle q r 0).Edge line) (2*r+2) ∧
    Tendsto (fun k => (value q r 0 k:ℝ)/g (2*r) k) atTop (nhds 0) ∧
    Tendsto (fun k => (g (2*(r+1)) k:ℝ)/value q r 0 k) atTop (nhds 0) := by
  have chainLaw (d) (hd : 2 ≤ d) : Exact (range (2*(2*d)+1)) (loose (2*d)) (2*d+1) := by
    apply exactOf (C:=16*(d:ℝ)+11) (by positivity)
    · exact fun k hk => ⟨_,Ranks.exact_g (by omega) hk⟩
    simpa only [Law,power,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using
      (Ranks.paired_order hd).1
  have p := evenPath hq hr (Nat.zero_le r)
  exact ⟨p,(chainLaw r hr).ratio p (by omega) (by omega),
    p.ratio (chainLaw (r+1) (by omega)) (by omega) (by omega)⟩

theorem smallExample :
    (bundle 3 2 0).vertices.card = 23 ∧
    Graph.Connected ((bundle 3 2 0).Edge line) (bundle 3 2 0).vertices ∧
    Two (bundle 3 2 0).vertices ((bundle 3 2 0).Edge line) ∧
    Exact (bundle 3 2 0).vertices ((bundle 3 2 0).Edge line) 6 ∧ power 6 = (7:ℝ)/6 := by
  have p := pathLaw (by decide : 1 ≤ 3) (by decide : 2 ≤ 2) (Nat.zero_le 2)
  exact ⟨by decide +kernel,p.1,p.2.1,p.2.2,by norm_num [power]⟩

/-- Compare two positions on exactly the same chain. We measure the
root position from the left end and keep the longer side on the left. -/
theorem moveRoot (hq : 3 ≤ q) (hm : 4 ≤ m) (a : m ≤ 2*r) (b : r < j) (d : j ≤ m) :
    Tendsto (fun k => (value q j (m-j) k:ℝ)/value q r (m-r) k) atTop (nhds 0) :=
  (evenPath hq (show 2 ≤ r by omega) (show m-r ≤ r by omega)).ratio
    (evenPath hq (show 2 ≤ j by omega) (show m-j ≤ j by omega)) (by omega) (by omega)

/-- Even with the unrooted input fixed and both ends distant, there
are more distinguishable positions than any proposed finite alphabet. -/
theorem noFiniteTags (hq : 3 ≤ q) (N B : ℕ) :
    ∃ m : ℕ, 4 ≤ m ∧
      Law (range (2*m+1)) (loose m) (m/2) ∧
      ∀ tag : ℕ → Fin N, ∃ i j, m ≤ 2*i ∧ B ≤ i ∧ i < j ∧ j+B ≤ m ∧ tag i = tag j ∧
        Tendsto (fun k => (value q j (m-j) k:ℝ)/value q i (m-i) k) atTop (nhds 0) := by
  let d := N+B+2
  let m := 2*d
  have hm : 4 ≤ m := by unfold m d;omega
  refine ⟨m,hm,curve hm,?_⟩
  intro tag
  obtain ⟨u,v,ne,same⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun a : Fin (N+1) => tag (d+a.val)) (by simp)
  have diff : u.val ≠ v.val := fun e => ne (Fin.ext e)
  have h (w : Fin (N+1)) : m ≤ 2*(d+w.val) ∧ B ≤ d+w.val ∧ d+w.val+B ≤ m := by
    unfold m d;omega
  rcases lt_or_gt_of_ne diff with a|a
  · exact ⟨d+u.val,d+v.val,(h u).1,(h u).2.1,by omega,(h v).2.2,same,
      moveRoot hq hm (h u).1 (by omega) (by have := h v;omega)⟩
  exact ⟨d+v.val,d+u.val,(h v).1,(h v).2.1,by omega,(h u).2.2,same.symm,
    moveRoot hq hm (h v).1 (by omega) (by have := h u;omega)⟩

end Rainbow.Substitution
