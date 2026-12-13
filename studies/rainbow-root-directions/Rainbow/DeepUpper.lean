import Rainbow.ExchangeBank
import Rainbow.Concentration

open Finset
namespace Rainbow.Cascade
open Long Nested Cuts ChainRate
variable {k n m r x p : ℕ}

theorem atPeak (hr : 2 ≤ r) (xp : 1 ≤ x) (fit : x^r ≤ k)
    (hn : (8*r+12)*k*x ≤ n) (e : Money k) (sum : (∑ i, e i) = n.choose 2)
    (j : Fin k) (pay : 4*k^2 ≤ e j*x^(2*r-1)) :
    ∃ c : Fin n → Fin n → Fin k, Matches e c ∧
      ∀ m ≥ 2*r, ¬ Graph.Copy c (range (2*m+1)) (loose m) := by
  let s := k/x^r+1
  let M := k*x
  let N := 8*M
  let w := fun i : ℕ => s*x^(i+1)
  let h := r-2
  let W := fun i : ℕ => if i ≤ s then i else w (i-(s+1))
  have pr : 0 < x^r := by positivity
  have hk := pr.trans_le fit
  have sp : 0 < s := Nat.succ_pos _
  have km : k ≤ M := Nat.le_mul_of_pos_right k xp
  have a : k ≤ s*x^r := by
    unfold s
    rw [Nat.succ_mul]
    exact (show k < k/x^r*x^r+x^r from Nat.lt_div_mul_add pr).le
  have b : s*x^r ≤ 2*k := by unfold s;rw [Nat.succ_mul];have := Nat.div_mul_le_self k (x^r);omega
  have pos (i) : 0 < w i := by unfold w;positivity
  have mono : Monotone w := fun _ _ z => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right xp (by omega))
  have sv : s ≤ w 0 := by simpa [w] using Nat.le_mul_of_pos_right s xp
  have read (i) : W (s+1+i) = w i := by simp [W,show ¬s+1+i ≤ s by omega]
  have mid : W (s+1) = w 0 := read 0
  have gap (i) : W i ≤ s ∨ w 0 ≤ W i := by
    unfold W
    split
    · exact .inl (by assumption)
    exact .inr (mono (Nat.zero_le _))
  have mw : Monotone W := by
    intro i j ij
    unfold W
    split_ifs with a b
    · exact ij
    · exact a.trans (sv.trans (mono (Nat.zero_le _)))
    · omega
    exact mono (by omega)
  have eq : w h*x = s*x^r := by
    unfold w
    rw [mul_assoc,← pow_succ,show h+1+1=r by unfold h;omega]
  have room : w h ≤ 2*k := (Nat.le_mul_of_pos_right _ xp).trans (eq.le.trans b)
  have size : w h + (N+h*N+2*M) ≤ n := by
    change (8*r+12)*k*x ≤ n at hn
    unfold N M h
    unfold h at room
    unfold M at km
    linarith only [Nat.mul_le_mul_right (8*(k*x)) (Nat.sub_le r 2),hn,room,km,
      Nat.zero_le (k*x)]
  let y := n-(w h+h*N+2*M)
  have ny : N ≤ y := by unfold y;omega
  have len : n = w h+(y+h*N+2*M) := by unfold y;omega
  have big : k*k ≤ y*w h := by
    have my : k*x ≤ y := by unfold N M at *;omega
    linarith only [Nat.mul_le_mul_right (w h) my,Nat.mul_le_mul_left k (a.trans_eq eq.symm)]
  have ratio (i) : k*w (i+1) ≤ N*w i := by
    have e : w (i+1) = x*w i := by unfold w;rw [pow_succ];ring
    rw [e,← mul_assoc]
    exact Nat.mul_le_mul_right _ (show k*x ≤ 8*(k*x) by omega)
  have lock : toll (w 0) s ≤ e j := by
    have le : toll (w 0) s ≤ s^2*x := by
      unfold toll
      have e : w 0 = s*x := by simp [w]
      linarith only [twice s,Nat.zero_le s,congrArg (s*·) (Nat.sub_add_cancel sv),
        congrArg (s*·) e,Nat.zero_le (s*s)]
    apply le_of_mul_le_mul_right _ (show 0 < x^(2*r-1) by positivity)
    apply (Nat.mul_le_mul_right _ le).trans
    apply le_trans _ pay
    rw [mul_assoc,← pow_succ',show 2*r-1+1=r*2 by omega,pow_mul,← mul_pow]
    simpa [mul_pow] using Nat.pow_le_pow_left b 2
  have bn : 4*k ≤ N := by unfold N;omega
  have start : k*w 0 ≤ M*s := by simp [w,M];exact le_of_eq (by ring)
  obtain ⟨f,l,plan,paid⟩ := exchangeBank (W:=W) hk km ny bn ny sp sv start pos mono ratio big
    (fun i hi => ⟨i,by simp [W,hi]⟩) (fun i => ⟨_,(read i).symm⟩) e sum len j lock
  obtain ⟨_,c,Y,a,p,q,sc,count,band,all,_⟩ := build j sv gap plan
    (univ : Finset (Fin n)) (by simpa using len)
  refine ⟨c,⟨sc,fun i => by rw [count,paid]⟩,?_⟩
  intro m hm
  rw [← mid] at band
  apply flexible band mw hr _ hm
  rw [read]
  exact all

theorem deepUpper (hr : 2 ≤ r) (hm : 2*r ≤ m) (xp : 1 ≤ x) (fit : x^r ≤ k)
    (px : p ≤ x^(2*r+1)) : Good m k p ((8*r+12)*k*x) := by
  intro n hn e sum conc
  have hk : 0 < k := lt_of_lt_of_le (by positivity) fit
  have kn : 8*(k*x) ≤ n := by linarith only [hn,Nat.zero_le (r*k*x),Nat.zero_le (k*x)]
  have np : 2 ≤ n := by have := Nat.mul_pos hk xp;omega
  obtain ⟨I,sz,tail⟩ := conc
  have both := sum_add_sum_compl I e
  have large : ∃ i, 4*k^2 ≤ e i * x^(2*r-1) := by
    by_contra! no
    have z : (∑ i ∈ I, e i)*x^(2*r-1) ≤ x^(2*r+1)*(4*k^2) := by
      rw [sum_mul]
      apply (sum_le_sum (s:=I) (fun i _ => (no i).le)).trans
      rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ (sz.trans px)
    rw [show 2*r+1=2+(2*r-1) by omega,pow_add,mul_right_comm (x^2)] at z
    have le := le_of_mul_le_mul_right z (show 0 < x^(2*r-1) by positivity)
    change _ ≤ edges n at tail
    change _ = edges n at sum
    linarith only [tail,both,sum,le,twice n,Nat.mul_le_mul_left n np,
      Nat.mul_self_le_mul_self kn,show 0 < (k*x)^2 by positivity]
  obtain ⟨j,b⟩ := large
  obtain ⟨c,mt,w⟩ := atPeak hr xp fit hn e sum j b
  exact ⟨c,mt,w m hm⟩

end Rainbow.Cascade
