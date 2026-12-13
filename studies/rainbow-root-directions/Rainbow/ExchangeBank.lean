import Rainbow.Mirror
import Rainbow.Trim

open Finset
namespace Rainbow.Cascade
open Long Nested Cuts
variable {k u v s z m a x h N M r : ℕ} {w W : ℕ → ℕ}

lemma allowMore {f : Money k} (p : Ledger w u v s a z f)
    (inc : ∀ i, ∃ j, w i = W j) : Ledger W u v s a z f := by
  induction p with
  | base b => exact .base b
  | step _ l g i j ih =>
    obtain ⟨b,rfl⟩ := g
    exact ih.step l (inc b) i j

lemma outerPay (hk : 1 ≤ k) (bn : 4*k ≤ N) (nx : N ≤ x)
    (start : k*w 0 ≤ M*s) (pos : ∀ i, 0 < w i) (mono : Monotone w)
    (ratio : ∀ i, k*w (i+1) ≤ N*w i) (big : k*k ≤ x*w h)
    (e : Money k) (sum : (∑ i, e i) = seed (w h) (w 0) s + bill (w h) (x+h*N) + M*s) :
    ∃ (f g : Money k), Ledger w (w h) (w 0) s (w 0) (x+h*N) f ∧
      (∑ i, g i) = M*s ∧ ∀ i, e i = f i + g i := by
  obtain ⟨P,C,ok,pay,consume⟩ := stock (u:=w h) (v:=w 0) (s:=s) hk bn start pos mono ratio h
  have readyAll := with_ready (N:=x) ok (pos h) pay
  have p := openBank (w:=w) (s:=s) hk (mono (Nat.zero_le h)) (big.trans (Nat.le_add_left ..))
    (pay.trans (Nat.le_add_right ..)) readyAll
  have q := batch (show 0 < x by omega) p le_rfl ⟨h,rfl⟩ le_rfl (fun _ _ => safe6 hk big)
  rw [zero_add] at q
  exact consume x nx le_rfl q e sum

lemma capital (hk : 1 ≤ k) (_sv : s ≤ v) (_vu : v ≤ u)
    (km : k ≤ M) (mz : 8*M ≤ z) (price : a+s+1=2*(u+z+M)) :
    k*a ≤ seed u v s + bill u z + M*s := by
  unfold bill
  linarith only [Nat.mul_le_mul_left k (show a ≤ 2*(u+z+M) by omega),
    Nat.mul_le_mul_right z km,Nat.mul_le_mul_left z mz,Nat.mul_le_mul_left k mz,
    Nat.mul_le_mul_left u (show 2*k ≤ z by omega),twice z,
    Nat.le_mul_of_pos_left z hk,Nat.zero_le (seed u v s),Nat.zero_le (M*s),
    Nat.zero_le (k*M),Nat.zero_le (k*z)]

lemma payIdentity (sv : s ≤ v) (vu : v ≤ u) (price : a+s+1=2*(u+z+M)) :
    edges (u+(z+2*M)) = seed u v s + bill u z + M*s + M*a + toll v s := by
  have hv := cross s (v-s)
  rw [Nat.add_sub_of_le sv] at hv
  have hu := cross v (u-v)
  rw [Nat.add_sub_of_le vu] at hu
  unfold seed bill toll
  linarith only [hv,hu,twice (u+(z+2*M)),twice u,twice z,
    congrArg (fun t => M*t) price]

/-- A single colour pays for the exceptional rectangle. The pair
    payments below it have no minimum positive width. -/
theorem exchangeBank {n : ℕ} (hk : 1 ≤ k) (km : k ≤ M) (mx : 8*M ≤ x)
    (bn : 4*k ≤ N) (nx : N ≤ x) (sp : 0 < s) (sv : s ≤ w 0)
    (start : k*w 0 ≤ M*s) (pos : ∀ i, 0 < w i) (mono : Monotone w)
    (ratio : ∀ i, k*w (i+1) ≤ N*w i) (big : k*k ≤ x*w h)
    (allow : ∀ t ≤ s, ∃ i, t = W i) (inc : ∀ i, ∃ j, w i = W j)
    (e : Money k) (sum : (∑ i, e i) = edges n)
    (len : n = w h+(x+h*N+2*M)) (j : Fin k) (lock : toll (w 0) s ≤ e j) :
    ∃ (f : Money k) (l : ℕ), Ledger W (w h) (w 0) s l (x+h*N+2*M) f ∧
      ∀ i, f i + (if i=j then toll (w 0) s else 0) = e i := by
  let z := x+h*N
  let a := 2*(w h+z+M) - (s+1)
  have vu := mono (Nat.zero_le h)
  have eq : a+s+1=2*(w h+z+M) := by unfold a;omega
  let U := range M
  have card : U.card = M := card_range _
  have cost : (∑ i, spend e j (toll (w 0) s) i) =
      (seed (w h) (w 0) s + bill (w h) z + M*s) + U.card*a := by
    have b := spent lock
    rw [sum] at b
    have sz : edges n = _ := (congrArg edges len).trans (payIdentity sv vu eq)
    rw [card];unfold z;omega
  obtain ⟨f,q,all,paid⟩ := prepay hk U _ cost (capital hk sv vu km (by unfold z;omega) eq)
  obtain ⟨d,g,ld,sg,fg⟩ := outerPay hk bn nx start pos mono ratio big f all
  obtain ⟨t,b,c,ts,gs⟩ := splitPieces hk sp U g (by rw [card,sg])
    (by rw [card];exact (card_le_univ _).trans (by simpa))
  obtain ⟨l,_,rows⟩ := reflectRows U t b c q allow (sv.trans vu) ts
    (fun i hi => (ts i hi).2.trans sv) (M:=a) (by rw [card];exact eq) (allowMore ld inc)
  rw [card] at rows
  refine ⟨_,l,rows,fun i => ?_⟩
  have b := refund lock i
  rw [paid,fg,gs] at b
  exact b

end Rainbow.Cascade
