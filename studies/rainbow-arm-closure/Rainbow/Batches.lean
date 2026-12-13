import Rainbow.Ledger

open Finset
namespace Rainbow.Cascade
open Cuts Nested Long
variable {k x u v s N r h : ℕ} {w : ℕ → ℕ}

/-- The same induction builds the account from the narrow end and consumes it
    from the wide end. No recursion is needed on the colour distribution. -/
lemma bank (hk : 1 ≤ k) (bn : 4*k ≤ N) (start : w 0 = 1) (mono : Monotone w)
    (ratio : ∀ i, k*w (i+1) ≤ N*w i) (h : ℕ) :
    ∃ (P : Pool k) (C : ℕ), ready P C ∧ (h = 0 ∧ P = emptyPool ∧ C = 0 ∨ k*w h ≤ C) ∧
      ∀ x ≥ N, w h ≤ u → Serve w u v s (w h) x P C →
        Serve (k:=k) w u v s 1 (x+h*N) emptyPool 0 := by
  have pn : 0 < N := by omega
  have pos (i : ℕ) : 0 < w i := by have := mono (Nat.zero_le i);omega
  induction h with
  | zero =>
    exact ⟨emptyPool,0,fun e he => funext fun i => Nat.eq_zero_of_le_zero
      ((single_le_sum (f:=e) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans he.le),
      .inl ⟨rfl,rfl,rfl⟩, fun x _ _ p => by simpa [start] using p⟩
  | succ h ih =>
    obtain ⟨P,C,ok,big,consume⟩ := ih
    have good : ready (withPackets P N (w h)) (C+N*w h) := by
      rcases big with ⟨rfl,rfl,rfl⟩|large
      · rw [start]
        intro e he
        exact ⟨0,e,rfl,Long.units N e (by simpa using he),by simp⟩
      exact with_ready ok (pos _) large
    refine ⟨_,_,good,.inr ((ratio h).trans (Nat.le_add_left ..)),?_⟩
    intro x nx le p
    have l := mono (Nat.le_succ h)
    have sm := l.trans le
    have a := batch pn p l ⟨h,rfl⟩ sm (fun y hy => outside6 sm (by omega) (by omega))
    rw [Nat.succ_mul,add_comm (h*N),← add_assoc]
    exact consume _ (by omega) sm a

theorem payments (hk : 1 ≤ k) (bn : 4*k ≤ N) (nx : N ≤ x) (start : w 0 = 1)
    (mono : Monotone w) (ratio : ∀ i, k*w (i+1) ≤ N*w i) (hh : h ≠ 0)
    (vu : v ≤ w h) (big : k*k ≤ x*w h)
    (e : Money k) (sum : (∑ i, e i) = seed (w h) v s + bill (w h) (x+h*N)) :
    Ledger w (w h) v s 1 (x+h*N) e := by
  obtain ⟨P,C,ok,b,consume⟩ := bank (u:=w h) (v:=v) (s:=s) hk bn start mono ratio h
  have pay := b.resolve_left (fun a => hh a.1)
  have pos : 0 < w h := by have := mono (Nat.zero_le h);omega
  have readyAll := with_ready (N:=x) ok pos pay
  have p := openBank (w:=w) (s:=s) hk vu (big.trans (Nat.le_add_left ..))
    (pay.trans (Nat.le_add_right ..)) readyAll
  have q := batch (show 0 < x by omega) p le_rfl ⟨h,rfl⟩ le_rfl (fun _ _ => safe6 hk big)
  rw [zero_add] at q
  obtain ⟨f,g,u,z,eq⟩ := consume x nx le_rfl q e (by simpa using sum)
  change g = 0 at z
  have : e = f := funext fun i => by simpa [z] using eq i
  rwa [this]

end Rainbow.Cascade
