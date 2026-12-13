import Rainbow.Width

open Finset
namespace Rainbow.ChainRate
open Cuts
variable {k r u N x : ℕ}

theorem extend_packets (hn : 2*k < N) (nx : N ≤ x)
    (hp : ready (add N (packets (k := k) N u)) (edges N + N*u)) :
    ready (add x (packets (k := k) x u)) (edges x + x*u) := by
  induction x, nx using Nat.le_induction with
  | base => exact hp
  | succ x hx ih =>
    intro e he
    rw [stepEdges,Nat.succ_mul] at he
    have room : k*(x+u) < ∑ i, e i := by
      linarith only [he,twice x,Nat.mul_le_mul_left x (show 2*k+1 ≤ x by omega),
        Nat.mul_le_mul_right u (show k ≤ x by omega),show 0 < x by omega,Nat.zero_le u]
    obtain ⟨i,hi⟩ := afford room
    have fit : x+u ≤ e i := by omega
    obtain ⟨f,g,p,⟨w,ws,hg⟩,eq⟩ := ih (spend e i (x+u)) (by have := spent fit; omega)
    refine ⟨_,_,Plan.join i p (.single (show 1 ≤ 1 by decide)),
      ⟨fun j => w j + if j=i then 1 else 0,?_,fun _ => rfl⟩,?_⟩
    · simp [sum_add_distrib,Finset.sum_ite_eq',ws]
    intro j
    have re := refund fit j
    rw [eq,hg] at re
    change e j = f j + 0 + (if j=i then x*1 else 0) + (w j + if j=i then 1 else 0)*u
    rw [add_mul]
    by_cases hji : j=i <;> simp only [hji,if_true,if_false,one_mul,zero_mul,mul_one] at re ⊢ <;> omega

theorem plan {n : ℕ} (h : Regular k) (hn : 130*rate k ≤ n) (e : Money k)
    (he : (∑ i, e i) = edges n) :
    ∃ x u : ℕ, n = x+u ∧ ∃ f g : Money k, ∃ j : Fin k, Plan x f ∧
      (∑ i, g i) = x ∧ ∀ i, e i = f i + g i*u + if i = j then edges u else 0 := by
  obtain ⟨r,u,hr,hk,hl,hu,hw,small,pay,lim⟩ := width h
  let N := top k r
  have fit : N+u ≤ n := by exact_mod_cast lim.trans hn
  have enough : k*edges u < ∑ i, e i := by
    rw [he]
    exact pay.trans_le (Nat.choose_le_choose _ fit)
  obtain ⟨j,hj⟩ := afford enough
  have cost : edges u ≤ e j := by omega
  let x := n-u
  have ex : n = x+u := by unfold x;omega
  have aux : ready (add N (packets (k := k) N u)) (edges N + N*u) := by
    intro d hd
    have v := reserve_packets hr hk hl hu hw small k 0 (by omega)
    rw [show 7*k+k = 8*k by omega,zero_mul,add_zero] at v
    obtain ⟨f,g,a,⟨b,c,hb,hc,eq⟩,loc⟩ := v d hd
    change b = 0 at hb
    subst b
    exact ⟨f,c,a,hc,fun i => by simpa [eq] using loc i⟩
  have pn : 2*k < N := by
    have := h.pos
    unfold N top
    nlinarith
  have tot : (∑ i, spend e j (edges u) i) = edges x+x*u := by
    have := spent cost
    rw [ex,cross] at he
    omega
  obtain ⟨f,g,p,⟨w,ws,eq⟩,loc⟩ := extend_packets pn (show N ≤ x by omega) aux _ tot
  refine ⟨x,u,ex,f,w,j,p,ws,fun i => ?_⟩
  have re := refund cost i
  rw [loc,eq] at re
  exact re.symm
end Rainbow.ChainRate
