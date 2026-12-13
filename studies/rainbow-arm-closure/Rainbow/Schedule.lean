import Rainbow.Payments
open Finset
namespace Rainbow.Nested
open Cuts
variable {k x u v t N C r : ℕ}

lemma outside {y z : ℕ} (lt : t ≤ u) (big : 4*k ≤ y) (py : 0 < y) :
    k*(u+y-t)+(y+1)*t < edges (u-v) + bill u (y+1) + C + z*t := by
  rw [bill_next]
  unfold bill
  linarith only [Nat.mul_le_mul_left k (Nat.sub_le (u+y) t),twice y,
    Nat.zero_le C,Nat.zero_le (edges (u-v)),Nat.zero_le u,
    Nat.mul_le_mul_right (u-t) (show k ≤ y by omega),Nat.mul_le_mul_right y big,py, Nat.zero_le (z*t), Nat.mul_le_mul_left y lt, Nat.zero_le (k*t),Nat.zero_le (y*t),Nat.zero_le t,lt, congrArg (k*·) (show u+y-t = u-t+y by omega),congrArg (y*·) (Nat.sub_add_cancel lt),congrArg (k*·) (Nat.sub_add_cancel lt)]

set_option maxHeartbeats 800000 in
lemma schedule (hk : 1 ≤ k) (pr : 1 ≤ r) (kr : k ≤ r^5)
    (n : 4*k*r ≤ N) (nx : N ≤ x) (e : Money k)
    (sum : (∑ i, e i) = edges (r^4-r^3) + bill (r^4) (x+N+N+N+N)) :
    Rows (r^4) (r^3) 1 (x+N+N+N+N) e := by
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
  have p5 := with_ready (u:=r^4) (N:=x) p4 (by positivity) (by
    linarith only [Nat.mul_le_mul_right (r^3) kn,Nat.zero_le N,Nat.zero_le (N*r),Nat.zero_le (N*r^2)])
  have big : k*k ≤ x*r^4 := by
    linarith only [Nat.mul_le_mul_right (r^4) (kn.trans nx),Nat.mul_le_mul_left k kr]
  have h0 := core (u:=r^4) (v:=r^3) (by exact big.trans (Nat.le_add_left _ _)) p5
  have h1 := stack px h0 le_rfl (.inr rfl) le_rfl (fun y hy => safe hk big)
  rw [zero_add] at h1
  have a : r^3 ≤ r^4 := Nat.pow_le_pow_right pr (by decide)
  have b : r^2 ≤ r^3 := Nat.pow_le_pow_right pr (by decide)
  have d : r ≤ r^2 := by simpa using Nat.pow_le_pow_right pr (show 1 ≤ 2 by decide)
  have h2 := stack pn h1 a (.inl le_rfl) a (fun y hy => outside (by omega) (by omega) (by omega))
  have h3 := stack pn h2 b (.inl b) (b.trans a) (fun y hy => outside (by omega) (by omega) (by omega))
  have h4 := stack pn h3 d (.inl (d.trans b)) (d.trans (b.trans a)) (fun y hy => outside (by omega) (by omega) (by omega))
  have h5 := stack pn h4 pr (.inl (pr.trans (d.trans b))) (pr.trans (d.trans (b.trans a)))
    (fun y hy => outside (by omega) (by omega) (by omega))
  obtain ⟨f,g,p,z,eq⟩ := h5 e (by simpa using sum)
  change g = 0 at z
  have : e = f := funext fun i => by simpa [z] using eq i
  rwa [this]
end Rainbow.Nested
