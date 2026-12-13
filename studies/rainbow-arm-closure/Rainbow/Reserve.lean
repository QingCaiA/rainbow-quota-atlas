import Rainbow.UpperGrowth
import Rainbow.Bundle

/-! Keep the entire packet account separate from the reserve of cut cliques.
Only k times the width (not k squared) is needed in the latter account.
Adapted from the cut-plan lemmas in UpperGrowth and UpperPotential. -/
open Real Finset
namespace Rainbow.Cuts

def withPackets {k : ℕ} (P : Pool k) (N u : ℕ) : Pool k :=
  fun e => ∃ f g, P f ∧ packets N u g ∧ ∀ i, e i = f i + g i

theorem packets_commute {k : ℕ} {P : Pool k} {N u t : ℕ} :
    withPackets (add t P) N u = add t (withPackets P N u) := by
  funext e
  apply propext
  constructor
  · rintro ⟨f,g,⟨a,b,x,y,h⟩,z,j⟩
    exact ⟨a,_,x,⟨b,g,y,z,fun _ => rfl⟩,fun i => by rw [j,h,add_assoc]⟩
  · rintro ⟨a,b,x,⟨f,g,y,z,h⟩,j⟩
    exact ⟨_,g,⟨a,f,x,y,fun _ => rfl⟩,z,fun i => by rw [j,h,add_assoc]⟩

theorem with_ready {k C u N : ℕ} {P : Pool k} (hp : ready P C) (hu : 0 < u)
    (large : k*u ≤ C) : ready (withPackets P N u) (C+N*u) := by
  intro e he
  have take (m : ℕ) (e : Money k) (he : (∑ i, e i) = C+m*u) :
      withPackets P m u e := by
    induction m generalizing e with
    | zero =>
      refine ⟨e,0,hp _ (by simpa using he),⟨0,by simp,by simp⟩,by simp⟩
    | succ m ih =>
      rw [Nat.succ_mul] at he
      obtain ⟨i,hi⟩ := afford (e := e) (d := u) (by omega)
      have fit : u ≤ e i := by omega
      obtain ⟨f,g,p,⟨w,ws,hg⟩,eq⟩ := ih (spend e i u) (by have := spent fit; omega)
      refine ⟨f,_,p,⟨fun j => w j + if j = i then 1 else 0,?_,fun _ => rfl⟩,?_⟩
      · simp [sum_add_distrib,Finset.sum_ite_eq',ws]
      intro j
      have re := refund fit j
      rw [eq,hg] at re
      change e j = f j + (w j + (if j = i then 1 else 0))*u
      rw [add_mul,← add_assoc]
      by_cases hji : j = i <;> simpa [hji] using re.symm
  exact take N e he

theorem packet_progress {u k r x X C : ℕ} (hr : 64 ≤ r) (hk : r*r ≤ k)
    (hlog : 128 * (u:ℝ) ≤ r * (r:ℝ) * log r)
    (hX : 4*k*r ≤ X) (hx : 0 < x) (hxn : x ≤ top k r)
    (hs : x < 16*k ∨ edges x ≤ k*top k r)
    (hpot : (big k r : ℝ)*(log X - log x) ≤ 16 * (C:ℝ)) :
    k*u ≤ C := by
  have hk' : 1 ≤ k := by nlinarith
  have hs' : x*x ≤ 64*k*k*r := by
    rcases hs with h|h
    · nlinarith [Nat.mul_le_mul_left (k*k) hr]
    · unfold top at h hxn
      nlinarith only [twice x,h,hxn,Nat.mul_le_mul_left (k*r) hk']
  have hsq : x*x*r ≤ 4*(X*X) := by
    nlinarith only [Nat.mul_le_mul_right r hs', Nat.mul_self_le_mul_self hX]
  have hpow : x^4*r ≤ X^4 := by
    apply le_of_mul_le_mul_right _ (show 0<r by omega)
    nlinarith only [Nat.mul_self_le_mul_self hsq, Nat.mul_le_mul_left (X^4) hr,
      Nat.zero_le (X^4)]
  have hpow' : (x:ℝ)^4*r ≤ (X:ℝ)^4 := by exact_mod_cast hpow
  have hlog' := log_le_log (by positivity) hpow'
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow] at hlog'
  norm_num at hlog'
  have haux : log r ≤ 4*(log X-log x) := by linarith only [hlog']
  have h1 := mul_le_mul_of_nonneg_left haux (show 0 ≤ (big k r:ℝ) by positivity)
  have h2 := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) k)
  unfold big at hpot h1
  push_cast at hpot h1
  have hC : (k:ℝ)*u ≤ C := by nlinarith only [hpot,h1,h2,Nat.cast_nonneg (α := ℝ) C]
  exact_mod_cast hC

/-- Repeatedly split off a secondary clique using one large colour.
The secondary cliques add to the reserve. Each has a size that the
original reserve alone can accommodate. -/
theorem grow_packets {k u N r X x C : ℕ} {e : Money k} {P : Pool k}
    (hr : 64 ≤ r) (hk : r*r ≤ k) (hl : 128*(u:ℝ) ≤ r*(r:ℝ)*log r)
    (hu : 0 < u) (hw : k*k ≤ N*u) (hX : 4*k*r ≤ X) (hx : 0 < x) (hxn : x ≤ top k r)
    (hC : k * edges r ≤ C) (hp : ready P C)
    (he : (∑ i, e i) = edges x + C + N*u)
    (hg : ∀ i, e i < top k r ∨ big k r ≤ e i)
    (hpot : (big k r : ℝ)*(log X - log x) ≤ 16*(C:ℝ)) :
    add x (withPackets P N u) e := by
  induction x using Nat.strong_induction_on generalizing C e P with
  | h x ih =>
    by_cases hfinish : k*u ≤ C
    · exact stars (with_ready hp hu hfinish) (.inl (hw.trans (Nat.le_add_left _ _))) e (by rw [← add_assoc]; exact he)
    have hwide : ¬(x < 16*k ∨ edges x ≤ k*top k r) :=
      fun h => hfinish (packet_progress hr hk hl hX hx hxn h hpot)
    obtain ⟨i,hi⟩ : ∃ i, big k r ≤ e i := by
      by_contra! h
      have hh : (∑ i, e i) ≤ ∑ _ : Fin k, top k r := by
        exact sum_le_sum fun j _ => ((hg j).resolve_right (not_le.mpr (h j))).le
      simp at hh
      omega
    obtain ⟨t,y,hxy,hy,ht,hty,htD,hpay,hgain,hgap⟩ :=
      splitSize hr hk (by omega) hxn hi
    have hnext : ready (add t P) (edges t + C) :=
      stars hp (.inr ((Nat.mul_le_mul_left k htD).trans hC))
    subst x
    apply splitCut hpay
    rw [← packets_commute]
    apply ih y (by omega) hy (by omega) (hC.trans (Nat.le_add_left _ _)) hnext
    · rw [cross] at he
      have := spent hpay
      omega
    · intro j
      by_cases hji : j = i
      · subst j
        simpa [spend] using hgap
      · simpa [spend,hji] using hg j
    · have := save hy ht hgain
      rw [Nat.cast_add (edges t)]
      linarith only [hpot,this]

/-- Use only the initially small balances, stopping once each is below
the initial order. This leaves all the large balances available. -/
theorem trim_packets {k u N r x : ℕ} {e : Money k}
    (hr : 64 ≤ r) (hk : r*r ≤ k) (hl : 128*(u:ℝ) ≤ r*(r:ℝ)*log r)
    (hu : 0 < u) (hw : k*k ≤ N*u) (hn : N*u ≤ (k*r)*(k*r)) (hxn : x ≤ top k r) (he : (∑ i, e i) = edges x + k * edges r + N*u)
    (hm : 17*(k*r)*(k*r) ≤ mass r e) :
    add x (withPackets (many k r emptyPool) N u) e := by
  induction x using Nat.strong_induction_on generalizing e with
  | h x ih =>
    have hk' : 1 ≤ k := by nlinarith
    have hx := stillLarge (x := x) (r := r) hk' (by linarith only [hm.trans mass_le,he,hn])
    have hx' : 0 < x := by nlinarith
    by_cases hg : ∀ i, e i < top k r ∨ big k r ≤ e i
    · apply grow_packets hr hk hl hu hw hx hx' hxn le_rfl (clusters k r) he hg
      simp
      positivity
    push_neg at hg
    obtain ⟨i,hi,hi'⟩ := hg
    cases x with
    | zero => omega
    | succ x =>
      have hpay : x ≤ e i := by omega
      apply star hpay
      apply ih x (by omega) (by omega)
      · have := spent hpay
        rw [stepEdges] at he
        omega
      · rwa [mass_spend hi']

/-- Split k equal cliques off a clique on 8kr vertices. -/
theorem reserve_packets {k u N r : ℕ}
    (hr : 64 ≤ r) (hk : r*r ≤ k) (hl : 128*(u:ℝ) ≤ r*(r:ℝ)*log r)
    (hu : 0 < u) (hw : k*k ≤ N*u) (hn : N*u ≤ (k*r)*(k*r)) (m p : ℕ) (hmp : m+p=k) :
    ready (add ((7*k+m)*r) (withPackets (many p r (emptyPool (k := k))) N u))
      (edges ((7*k+m)*r) + p*edges r + N*u) := by
  have hkr : 1 ≤ k*r := by nlinarith
  induction m generalizing p with
  | zero =>
    have : p=k := by omega
    subst p
    intro e he
    rw [add_zero] at he ⊢
    apply trim_packets hr hk hl hu hw hn (by unfold top; nlinarith) he
    have h := total_le (e := e) (r := r)
    unfold big at h
    nlinarith only [h,he,twice (7*k*r),Nat.zero_le (N*u),Nat.zero_le (k*edges r),
      Nat.mul_le_mul_left (k*r) hkr,Nat.zero_le (k*r)]
  | succ m ih =>
    intro e he
    rw [← add_assoc,Nat.succ_mul] at he ⊢
    let y := (7*k+m)*r
    have hy : 7*(k*r) ≤ y := by unfold y; nlinarith
    have hy' : 0 < y := by omega
    have hpay : k*(y*r) < ∑ i, e i := by
      change (∑ i, e i) = edges (y+r) + p*edges r + N*u at he
      nlinarith only [twice (y+r),he,Nat.zero_le (p*edges r + N*u),
        Nat.mul_le_mul_left y hy, Nat.mul_le_mul_left y (show 1 ≤ r by omega),
        Nat.mul_le_mul_left r (show 1 ≤ r by omega),hy',Nat.zero_le (k*r*y)]
    obtain ⟨i, hi⟩ := afford hpay
    apply splitCut (Nat.le_of_succ_le hi)
    rw [← packets_commute]
    apply ih (p+1) (by omega)
    have := spent (Nat.le_of_succ_le hi)
    rw [cross] at he
    rw [Nat.succ_mul p (edges r)]
    unfold y at this ⊢
    omega

end Rainbow.Cuts
