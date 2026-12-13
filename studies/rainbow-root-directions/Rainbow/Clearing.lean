import Rainbow.LongCore3
import Rainbow.LongCore1
import Rainbow.WindowLaw

/- Filling.lean (chain-powers) -/
section
open Finset
namespace Rainbow

variable {k n : ℕ}

noncomputable def ascending (S : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  S.offDiag.filter fun p => p.1 < p.2

lemma ascending_size (S : Finset (Fin n)) :
    (ascending S).card = S.card.choose 2 := by
  have h : S.offDiag.card = 2*(ascending S).card := upper_half _ (by
    intro x y he
    obtain ⟨a,b,c⟩ := mem_offDiag.mp he
    exact ⟨mem_offDiag.mpr ⟨b,a,c.symm⟩,c⟩)
  rw [offDiag_card] at h
  rw [Nat.choose_two_right,Nat.mul_sub,mul_one,h,Nat.mul_div_cancel_left _ (by decide)]

/-- Fill the unspecified edges on and across the deleted set, with the given
remaining balances. No assumption on the colours already assigned inside S. -/
theorem fillOutside (hk : 1 ≤ k) (S : Finset (Fin n)) (c : Fin n → Fin n → Fin k)
    (sc : ∀ x y, c x y = c y x) (f g e : Fin k → ℕ)
    (paid : ∀ i, mass c S {i} = 2*f i)
    (rest : S.card.choose 2 + (∑ i, g i) = n.choose 2)
    (total : ∀ i, e i = f i + g i) :
    ∃ d, Matches e d ∧ ∀ x ∈ S, ∀ y ∈ S, d x y = c x y := by
  let U := ascending (univ : Finset (Fin n)) \ ascending S
  have us : ascending S ⊆ ascending univ := by
    intro p hp
    obtain ⟨h,l⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨mem_univ _,mem_univ _,(mem_offDiag.mp h).2.2⟩,l⟩
  have count : (∑ i ∈ univ, g i) = U.card := by
    unfold U
    rw [card_sdiff us,ascending_size,ascending_size,card_univ,Fintype.card_fin]
    omega
  obtain ⟨u,hu⟩ := assignEdges ⟨0,hk⟩ g univ U count
  let d := fun x y => if x ∈ S ∧ y ∈ S then c x y else u (min x y,max x y)
  have sym (x y) : d x y = d y x := by simp only [d,and_comm,sc,min_comm,max_comm]
  refine ⟨d,⟨sym,fun i => ?_⟩,fun x hx y hy => if_pos ⟨hx,hy⟩⟩
  have half {a : Fin n → Fin n → Fin k} (s : ∀ x y, a x y = a y x) (T) :
      mass a T {i} = 2*((pairs a T {i}).filter (fun p => p.1 < p.2)).card :=
    upper_half _ (by
      intro x y he
      obtain ⟨hx,hy,hn,hc⟩ := mem_pairs.mp he
      exact ⟨mem_pairs.mpr ⟨hy,hx,hn.symm,by rwa [s]⟩,hn⟩)
  let X := (pairs c S {i}).filter (fun p => p.1 < p.2)
  let Y := U.filter (fun p => u p = i)
  have dis : Disjoint X Y := by
    apply disjoint_left.mpr
    intro p hp hy
    obtain ⟨e,l⟩ := mem_filter.mp hp
    obtain ⟨a,b,ne,_⟩ := mem_pairs.mp e
    exact (mem_sdiff.mp (mem_filter.mp hy).1).2 (mem_filter.mpr ⟨mem_offDiag.mpr ⟨a,b,ne⟩,l⟩)
  have split : ((pairs d univ {i}).filter fun p => p.1 < p.2) = X ∪ Y := by
    ext ⟨x,y⟩
    by_cases h : x < y
    · by_cases a : x ∈ S <;> by_cases b : y ∈ S <;>
        simp [X,Y,U,ascending,d,h,h.ne,a,b,mem_offDiag,min_eq_left h.le,max_eq_right h.le]
    simp [X,Y,U,ascending,h]
  have a : 2*X.card = 2*f i := (half sc S).symm.trans (paid i)
  have b : Y.card = g i := by simpa using hu i
  rw [half sym,split,card_union_of_disjoint dis,mul_add,a,b,total,mul_add]

end Rainbow
end

/- Avoid.lean (chain-powers) -/
section

open Finset
namespace Rainbow.Cascade
open Nested Long ChainRate
variable {V C : Type*} {Y : Finset V} {c : V → V → C}
  {j i : C} {p q : V → C} {m k n r d : ℕ} {a : V → ℕ} {w : ℕ → ℕ} {x y : V}

lemma zeroCharge (h : Live w 0 a j q x y i) (mono : Monotone w)
    (hx : w d ≤ a x) (hy : a y < w (d+1)) : i = q x := by
  rcases h with ⟨l,_,_⟩|⟨u,l,g,_⟩|⟨_,_,_,e⟩
  · omega
  · have : d < u := lt_of_not_ge (fun ud => (not_lt_of_ge (mono ud)) (hx.trans_lt l))
    have := mono (show d+1 ≤ u by omega)
    omega
  simpa using e

set_option maxHeartbeats 1100000 in
theorem avoid {S : Finset V} (h : Bands c S Y w 0 a j q p)
    (mono : Monotone w) (all : ∀ y ∈ Y, a y < w r) (hm : 2*r+3 ≤ m) :
    ¬ Inside c S m := by
  rintro ⟨f,sub,hf,rain⟩
  have mem (a : ℕ) (u : a ≤ 2*m) : a ∈ range (2*m+1) := mem_range.mpr (by omega)
  have diff {a b d e : ℕ} (aa : a ≤ 2*m) (bb : b ≤ 2*m) (dd : d ≤ 2*m) (ee : e ≤ 2*m)
      (ab : loose m a b) (de : loose m d e) (ne : (a≠d ∨ b≠e) ∧ (a≠e ∨ b≠d)) :
      c (f a) (f b) ≠ c (f d) (f e) := by
    intro eq
    rcases rain _ (mem _ aa) _ (mem _ bb) ab _ (mem _ dd) _ (mem _ ee) de eq with r|r <;> omega
  have tri (i a b d : ℕ) (hi : i < m) (ha : 2*i ≤ a ∧ a ≤ 2*i+2)
      (hb : 2*i ≤ b ∧ b ≤ 2*i+2) (hd : 2*i ≤ d ∧ d ≤ 2*i+2)
      (ne : a≠b ∧ a≠d ∧ b≠d) : Blade c S (f a) (f b,f d) := by
    have ab : loose m a b := ⟨ne.1,i,by omega,ha.1,ha.2,hb⟩
    have ad : loose m a d := ⟨ne.2.1,i,by omega,ha.1,ha.2,hd⟩
    have bd : loose m b d := ⟨ne.2.2,i,by omega,hb.1,hb.2,hd⟩
    refine ⟨sub _ (mem b (by omega)),sub _ (mem d (by omega)),fun e => ne.1 (hf (mem _ (by omega)) (mem _ (by omega)) e),
      fun e => ne.2.1 (hf (mem _ (by omega)) (mem _ (by omega)) e),
      fun e => ne.2.2 (hf (mem _ (by omega)) (mem _ (by omega)) e),?_,?_,?_⟩
    · exact diff (by omega) (by omega) (by omega) (by omega) ab ad (by omega)
    · exact diff (by omega) (by omega) (by omega) (by omega) ab bd (by omega)
    · exact diff (by omega) (by omega) (by omega) (by omega) ad bd (by omega)
  have joint (i : ℕ) (lo : 1 ≤ i) (hi : i < m) : f (2*i) ∈ Y := by
    by_contra out
    have left := h.out _ (sub _ (mem (2*i) (by omega))) out _ _
      (tri (i-1) (2*i) (2*i-2) (2*i-1) (by omega) (by omega) (by omega) (by omega) (by omega))
    have right := h.out _ (sub _ (mem (2*i) (by omega))) out _ _
      (tri i (2*i) (2*i+1) (2*i+2) (by omega) (by omega) (by omega) (by omega) (by omega))
    have dis (b d : ℕ) (hb : 2*i-2 ≤ b ∧ b < 2*i) (hd : 2*i < d ∧ d ≤ 2*i+2) :
        c (f (2*i)) (f b) ≠ c (f (2*i)) (f d) :=
      diff (by omega) (by omega) (by omega) (by omega)
        ⟨by omega,i-1,by omega,by omega,by omega,by omega,by omega⟩
        ⟨by omega,i,by omega,by omega,by omega,by omega,by omega⟩ (by omega)
    rcases left with l|l <;> rcases right with r|r <;>
      exact dis _ _ (by omega) (by omega) (l.trans r.symm)

  have edge (i : ℕ) (lo : 1 ≤ i) (hi : i+1 < m) :
      Live w 0 a j q (f (2*i)) (f (2*(i+1))) (c (f (2*i)) (f (2*(i+1)))) :=
    h.hub _ (joint i lo (by omega)) _ (joint (i+1) (by omega) (by omega)) _
      (tri i (2*i) (2*(i+1)) (2*i+1) (by omega) (by omega) (by omega) (by omega) (by omega))
  have neq (i : ℕ) (lo : 1 ≤ i) (hi : i+2 < m) :
      c (f (2*i)) (f (2*(i+1))) ≠ c (f (2*(i+1))) (f (2*(i+1+1))) :=
    diff (by omega) (by omega) (by omega) (by omega)
      ⟨by omega,i,by omega,by omega,by omega,by omega,by omega⟩
      ⟨by omega,i+1,by omega,by omega,by omega,by omega,by omega⟩ (by omega)
  have trim (b : ℕ) (hb : b ≤ r) (i : ℕ) (lo : b+1 ≤ i) (hi : i+b < m) :
      a (f (2*i)) < w (r-b) := by
    induction b generalizing i with
    | zero => exact all _ (joint i lo (by omega))
    | succ b ih =>
      let d := r-(b+1)
      have l := ih (by omega) (i-1) (by omega) (by omega)
      have t := ih (by omega) (i+1) (by omega) (by omega)
      rw [show r-b=d+1 by unfold d;omega] at l t
      have e := edge (i-1) (by omega) (by omega)
      have ne := neq (i-1) (by omega) (by omega)
      rw [show i-1+1=i by omega] at e ne
      by_contra! high
      exact ne ((zeroCharge e.flip mono high l).trans
        (zeroCharge (edge i (by omega) (by omega)) mono high t).symm)
  have low (i) (hi : r+1 ≤ i) (l : i+r < m) : a (f (2*i)) < w 0 := by
    simpa using trim r le_rfl i hi l
  have x := low (r+1) le_rfl (by omega)
  have y := low (r+1+1) (by omega) (by omega)
  rcases edge (r+1) (by omega) (by omega) with ⟨h,_,_⟩|⟨u,_,p,_⟩|⟨u,_,p,_⟩
  · omega
  · exact not_le_of_gt y ((mono (Nat.zero_le u)).trans p)
  · exact not_le_of_gt x ((mono (Nat.zero_le u)).trans p)

end Rainbow.Cascade
end

/- Hollow.lean (chain-powers) -/
section

open Finset
namespace Rainbow.Cascade
open Cuts Nested Long
variable {k x u v s N r h : ℕ} {w : ℕ → ℕ}

theorem payCore {D : ℕ} (hk : 1 ≤ k) (bn : 4*k ≤ N) (nx : N ≤ x)
    (start : k*w 0 ≤ D) (pos : ∀ i, 0 < w i) (mono : Monotone w)
    (ratio : ∀ i, k*w (i+1) ≤ N*w i) (big : k*k ≤ x*w h)
    (e : Money k) (sum : (∑ i, e i) = edges (w h+(x+h*N)) + D) :
    ∃ (f g : Money k), Ledger w (w h) 0 0 (w 0) (x+h*N) f ∧ (∑ i, g i) = D ∧ ∀ i, e i = f i + g i := by
  obtain ⟨P,C,ok,pay,consume⟩ := stock (u:=w h) (v:=0) (s:=0) hk bn start pos mono ratio h
  have readyAll := with_ready (N:=x) ok (pos h) pay
  have p := openBank (w:=w) (s:=0) hk (Nat.zero_le _) (big.trans (Nat.le_add_left ..))
    (pay.trans (Nat.le_add_right ..)) readyAll
  have q := batch (show 0 < x by omega) p le_rfl ⟨h,rfl⟩ le_rfl (fun _ _ => safe6 hk big)
  rw [zero_add] at q
  apply consume x nx le_rfl q e
  rw [sum,cross]
  simp [seed,bill,show edges 0 = 0 by rfl,mul_comm,add_assoc]

end Rainbow.Cascade
end

/- Deletion.lean (chain-powers) -/
section

open Finset
namespace Rainbow
open Long Cascade Nested Cuts
variable {m n k r h t x : ℕ}

/-- Every ordered quota has a realization admitting deletion of at most t vertices. -/
def Possible (m k n t : ℕ) :=
  ∀ e : Fin k → ℕ, (∑ i, e i) = n.choose 2 →
    ∃ c : Fin n → Fin n → Fin k, Matches e c ∧
      ∃ S : Finset (Fin n), n-S.card ≤ t ∧ ¬ Inside c S m

noncomputable def deletion (m k n : ℕ) : ℕ := sInf {t | Possible m k n t}

theorem deletionLeast (m n : ℕ) (hk : 1 ≤ k) :
    IsLeast {t | Possible m k n t} (deletion m k n) := by
  refine ⟨Nat.sInf_mem ?_,fun _ a => Nat.sInf_le a⟩
  refine ⟨n,?_⟩
  intro e he
  obtain ⟨c,h⟩ := any_budget hk e he
  refine ⟨c,h,∅,by simp,?_⟩
  rintro ⟨f,u,_⟩
  have := u 0 (mem_range.mpr (by omega))
  simp at this

lemma clearing {e : Fin k → ℕ} (hk : 1 ≤ k) (he : (∑ i, e i) = n.choose 2)
    {w : ℕ → ℕ} {X N D : ℕ}
    (bn : 4*k ≤ N) (nx : N ≤ X) (start : k*w 0 ≤ D) (pos : ∀ i, 0 < w i)
    (mono : Monotone w) (ratio : ∀ i, k*w (i+1) ≤ N*w i) (big : k*k ≤ X*w h)
    (len : w h + (X+h*N) + t = n) (area : edges (w h + (X+h*N)) + D = n.choose 2) :
    ∃ c : Fin n → Fin n → Fin k, Matches e c ∧ ∃ S : Finset (Fin n),
      n-S.card = t ∧ ∀ m ≥ 2*h+3, ¬ Inside c S m := by
  obtain ⟨f,g,l,sum,paid⟩ := payCore hk bn nx start pos mono ratio big e (he.trans area.symm)
  obtain ⟨S,_,sz⟩ := exists_subset_card_eq (s:=(univ : Finset (Fin n))) (n:=w h+(X+h*N))
    (by simp;omega)
  obtain ⟨_,c,Y,a,p,q,sc,cnt,b,all,_⟩ := build (⟨0,hk⟩ : Fin k) le_rfl
    (fun _ => .inr (Nat.zero_le _)) l S sz
  have cm (i) : mass c S {i} = 2*f i := by
    simpa [toll,show edges 0 = 0 by rfl] using cnt i
  obtain ⟨d,mt,fix⟩ := fillOutside hk S c sc f g e cm (by rw [sz,sum];exact area) paid
  refine ⟨d,mt,S,by omega,?_⟩
  rintro m hm ⟨u,su,inj,rain⟩
  apply avoid b mono all hm
  refine ⟨u,su,inj,?_⟩
  intro a ha b hb l v hv z hz t eq
  apply rain _ ha _ hb l _ hv _ hz t
  rwa [fix _ (su a ha) _ (su b hb),fix _ (su v hv) _ (su z hz)]


set_option maxHeartbeats 1000000 in
theorem clearUpper (hk : 1 ≤ k) (xp : 1 ≤ x) (hr : h ≤ r)
    (small : x^(h+2) ≤ k) (fit : span r*k*x ≤ n) (hm : 2*h+3 ≤ m) :
    deletion m k n * x^(h+2) ≤ 2*k := by
  let t := k / x^(h+2) + 1
  have tx : k ≤ t*x^(h+2) := by
    unfold t
    rw [Nat.succ_mul]
    have := Nat.mod_add_div k (x^(h+2))
    have := Nat.mod_lt k (by positivity : 0 < x^(h+2))
    rw [mul_comm (k / _)]
    omega
  have tx' : t*x^(h+2) ≤ 2*k := by
    unfold t
    rw [Nat.succ_mul]
    have := Nat.div_mul_le_self k (x^(h+2))
    omega
  apply le_trans _ tx'
  apply Nat.mul_le_mul_right
  apply (deletionLeast m n hk).2
  let w := fun i => t*x^(i+1)
  let N := 4*k*x
  have bn : 4*k ≤ N := Nat.le_mul_of_pos_right _ xp
  have wt : w h ≤ 2*k :=
    (Nat.mul_le_mul_left t (Nat.pow_le_pow_right xp (by omega))).trans tx'
  have tp : t ≤ 2*k := (Nat.le_mul_of_pos_right t (by positivity : 0 < x^(h+2))).trans tx'
  have np : w h + h*N + N + t ≤ n := by
    unfold span at fit
    have := Nat.le_mul_of_pos_right k xp
    unfold N
    linarith only [fit,wt,tp,this,hk,Nat.mul_le_mul_right (k*x) hr]
  let X := n-(w h+h*N+t)
  have nx : N ≤ X := by unfold X;omega
  have len : w h+(X+h*N)+t=n := by unfold X;omega
  have ratio (i) : k*w (i+1) ≤ N*w i := by
    have e : w (i+1) = x*w i := by unfold w;rw [pow_succ];ring
    rw [e,← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right x (by omega))
  have big : k*k ≤ X*w h := by
    have e : t*x^(h+2) = x*w h := by unfold w;rw [pow_succ];ring
    rw [e] at tx
    apply (Nat.mul_le_mul_left k tx).trans
    rw [← mul_assoc]
    apply Nat.mul_le_mul_right
    exact (Nat.mul_le_mul_right x (by omega : k ≤ 4*k)).trans nx
  let u := w h+(X+h*N)
  have start : k*w 0 ≤ edges t + u*t := by
    have a : k*x ≤ N := Nat.mul_le_mul_right x (by omega)
    have b : k*x ≤ u := by unfold u;omega
    have e : k*w 0 = k*x*t := by simp [w];ring
    rw [e]
    exact (Nat.mul_le_mul_right t b).trans (Nat.le_add_left ..)
  have area : edges u + (edges t + u*t) = n.choose 2 := by
    rw [← add_assoc,← cross,show u+t=n from len]
  intro e he
  obtain ⟨c,mt,S,del,free⟩ := clearing hk he bn nx start (fun i => by unfold w t;positivity)
    (fun i j ij => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right xp (by omega))) ratio big len area
  exact ⟨c,mt,S,del.le,free _ hm⟩

end Rainbow
end

