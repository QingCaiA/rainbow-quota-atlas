import Rainbow.Sums
open Finset
namespace Rainbow.Long
open Cuts Nested
variable {k x u v s t m N C r : ℕ}
lemma safe6 {y : ℕ} (hk : 1 ≤ k) (h : k*k ≤ x*u) :
    k*(u+y-u)+(y+1)*u < seed u v s + bill u (y+1) + C + (0+x)*u := by
  rw [Nat.add_sub_cancel_left,zero_add]
  unfold bill
  have aux : 2*k*y ≤ k*k + y*y := by
    have s : 2*(k:ℤ)*y ≤ (k:ℤ)*k + (y:ℤ)*y := by nlinarith [sq_nonneg ((k:ℤ)-y)]
    exact_mod_cast s
  linarith only [aux,twice (y+1),h,Nat.zero_le (seed u v s),Nat.zero_le C,
    Nat.mul_pos hk hk,Nat.zero_le y]
lemma outside6 {y z : ℕ} (lt : t ≤ u) (big : 4*k ≤ y) (py : 0 < y) :
    k*(u+y-t)+(y+1)*t < seed u v s + bill u (y+1) + C + z*t := by
  rw [bill_next]
  unfold bill
  linarith only [Nat.mul_le_mul_left k (Nat.sub_le (u+y) t),twice y,
    Nat.zero_le C,Nat.zero_le (seed u v s),Nat.zero_le u,
    Nat.mul_le_mul_right (u-t) (show k ≤ y by omega),Nat.mul_le_mul_right y big,py, Nat.zero_le (z*t), Nat.mul_le_mul_left y lt, Nat.zero_le (k*t),Nat.zero_le (y*t),Nat.zero_le t,lt, congrArg (k*·) (show u+y-t = u-t+y by omega),congrArg (y*·) (Nat.sub_add_cancel lt),congrArg (k*·) (Nat.sub_add_cancel lt)]

set_option maxHeartbeats 1500000 in
lemma schedule6 (hk : 1 ≤ k) (pr : 1 ≤ r) (kr : k ≤ r^7)
    (n : 4*k*r ≤ N) (nx : N ≤ x) (e : Money k)
    (sum : (∑ i, e i) = seed (r^6) (r^5) (r^4) + bill (r^6) (x+N+N+N+N+N+N)) :
    Steps (r^6) (r^5) (r^4) 1 (x+N+N+N+N+N+N) e := by
  have kn : k*r ≤ N := by linarith only [n,Nat.zero_le (k*r)]
  have bn : 4*k ≤ N := (Nat.le_mul_of_pos_right _ pr).trans n
  have pn : 0 < N := by omega
  have px : 0 < x := by omega
  have p1 : ready (withPackets (emptyPool (k:=k)) N 1) (0+N*1) := by
    intro w z
    exact ⟨0,w,rfl,units N w (by simpa using z),by simp⟩
  have p2 := with_ready (N:=N) p1 pr (by simpa using kn)
  have p3 := with_ready (u:=r^2) (N:=N) p2 (by positivity) (by
    linarith only [Nat.mul_le_mul_right r kn,Nat.zero_le N])
  have p4 := with_ready (u:=r^3) (N:=N) p3 (by positivity) (by
    linarith only [Nat.mul_le_mul_right (r^2) kn,Nat.zero_le N,Nat.zero_le (N*r)])
  have p5 := with_ready (u:=r^4) (N:=N) p4 (by positivity) (by
    linarith only [Nat.mul_le_mul_right (r^3) kn,Nat.zero_le N,Nat.zero_le (N*r^1),Nat.zero_le (N*r^2)])
  have p6 := with_ready (u:=r^5) (N:=N) p5 (by positivity) (by
    linarith only [Nat.mul_le_mul_right (r^4) kn,Nat.zero_le N,Nat.zero_le (N*r^1),Nat.zero_le (N*r^2),Nat.zero_le (N*r^3)])
  have p7 := with_ready (u:=r^6) (N:=x) p6 (by positivity) (by
    linarith only [Nat.mul_le_mul_right (r^5) kn,Nat.zero_le N,Nat.zero_le (N*r^1),Nat.zero_le (N*r^2),Nat.zero_le (N*r^3),Nat.zero_le (N*r^4)])
  have big : k*k ≤ x*r^6 := by
    linarith only [Nat.mul_le_mul_right (r^6) (kn.trans nx),Nat.mul_le_mul_left k kr]
  have co : k*r^6 ≤ x*r^6 := Nat.mul_le_mul_right _ (by omega)
  have h0 := start6 hk (u:=r^6) (v:=r^5) (s:=r^4) (Nat.pow_le_pow_right pr (by decide))
    (big.trans (Nat.le_add_left _ _)) (co.trans (Nat.le_add_left _ _)) p7
  have h1 := stack6 px h0 le_rfl (.inr (.inr rfl)) le_rfl (fun y hy => safe6 hk big)
  rw [zero_add] at h1
  have l5 : r^5 ≤ r^6 := Nat.pow_le_pow_right pr (by decide)
  have l4 : r^4 ≤ r^5 := Nat.pow_le_pow_right pr (by decide)
  have l3 : r^3 ≤ r^4 := Nat.pow_le_pow_right pr (by decide)
  have l2 : r^2 ≤ r^3 := Nat.pow_le_pow_right pr (by decide)
  have l1 : r ≤ r^2 := by simpa using Nat.pow_le_pow_right pr (show 1 ≤ 2 by decide)
  have h2 := stack6 (t:=r^5) pn h1 (by omega) (.inr (.inl rfl)) (by omega)
    (fun y hy => outside6 (by omega) (by omega) (by omega))
  have h3 := stack6 (t:=r^4) pn h2 (by omega) (.inl (by omega)) (by omega)
    (fun y hy => outside6 (by omega) (by omega) (by omega))
  have h4 := stack6 (t:=r^3) pn h3 (by omega) (.inl (by omega)) (by omega)
    (fun y hy => outside6 (by omega) (by omega) (by omega))
  have h5 := stack6 (t:=r^2) pn h4 (by omega) (.inl (by omega)) (by omega)
    (fun y hy => outside6 (by omega) (by omega) (by omega))
  have h6 := stack6 (t:=r) pn h5 (by omega) (.inl (by omega)) (by omega)
    (fun y hy => outside6 (by omega) (by omega) (by omega))
  have h7 := stack6 (t:=1) pn h6 (by omega) (.inl (by omega)) (by omega)
    (fun y hy => outside6 (by omega) (by omega) (by omega))
  obtain ⟨f,g,p,z,eq⟩ := h7 e (by simpa using sum)
  change g = 0 at z
  have : e = f := funext fun i => by simpa [z] using eq i
  rwa [this]

end Rainbow.Long
