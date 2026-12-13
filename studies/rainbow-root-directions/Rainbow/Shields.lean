import Rainbow.Design

open Finset
namespace Rainbow.Cascade
open Nested Long ChainRate
variable {V C : Type*} [DecidableEq V] {Y : Finset V} {c : V → V → C}
  {j : C} {p q : V → C} {m r t : ℕ} {a : V → ℕ} {w : ℕ → ℕ}

set_option maxHeartbeats 1100000 in
theorem innerCut {S : Finset V} (h : Bands c S Y w 0 a j q p)
    (mono : Monotone w) (all : ∀ y ∈ Y, a y < w r) (tr : t ≤ r) (hm : 2*t+1 ≤ m) (two : 2 ≤ m) :
    ¬ Inside c (S \ Cascade.front Y a (w (r-t))) m := by
  rintro ⟨f,inset,hf,rain⟩
  have sub (i) (hi : i ∈ range (2*m+1)) := (mem_sdiff.mp (inset i hi)).1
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

  have outer (i : ℕ) (hi : 1 ≤ i) (l : i < m) : w (r-t) ≤ a (f (2*i)) := by
    by_contra! small
    exact (mem_sdiff.mp (inset _ (mem (2*i) (by omega)))).2
      (mem_filter.mpr ⟨joint _ hi l,small⟩)
  by_cases zero : t = 0
  · exact not_lt_of_ge (outer 1 le_rfl (by omega)) (trim t tr 1 (by omega) (by omega))
  have bound (i) (hi : t ≤ i) (l : i ≤ t+1) : a (f (2*i)) < w ((r-t)+1) := by
    rw [show r-t+1=r-(t-1) by omega]
    exact trim (t-1) (by omega) i (by omega) (by omega)
  have x := bound t le_rfl (by omega)
  have y := bound (t+1) (by omega) le_rfl
  rcases edge t (by omega) (by omega) with ⟨l,_⟩|⟨u,l,k,_⟩|⟨u,l,k,_⟩
  · omega
  · rcases le_or_gt u (r-t) with e|e
    · exact (not_lt_of_ge (outer t (by omega) (by omega))) (l.trans_le (mono e))
    exact not_lt_of_ge ((mono e).trans k) y
  rcases le_or_gt u (r-t) with e|e
  · exact (not_lt_of_ge (outer (t+1) (by omega) (by omega))) (l.trans_le (mono e))
  exact not_lt_of_ge ((mono e).trans k) x

end Rainbow.Cascade

namespace Rainbow.Packing
open Cascade Long Nested Cuts
variable {n k x r : ℕ}

def Shields (r x : ℕ) (c : Fin n → Fin n → Fin k) :=
  ∃ Z : ℕ → Finset (Fin n), Antitone Z ∧ ∀ d ≤ r, 1 ≤ d →
    (Z d).card*x^d ≤ 2*k ∧
    (∀ L ≥ 1, roots c univ ∅ d L ⊆ Z d) ∧
    (∀ v T P, Twin c univ d v T P → v ∈ Z d) ∧
    (∀ m ≥ 2, 2*d ≤ m+1 → ¬Inside c (univ \ Z d) m)
set_option maxHeartbeats 1200000 in
theorem nestedCuts (hr : 1 ≤ r) (xp : 1 ≤ x) (fit : x^r ≤ k)
    (hn : (8*r+12)*k*x ≤ n) (e : Money k) (sum : (∑ i, e i) = n.choose 2) :
    ∃ c : Fin n → Fin n → Fin k, Matches e c ∧
      Shields r x c := by
  let s := k/x^r+1
  let M := k*x
  let N := 8*M
  let w := fun i : ℕ => s*x^i
  let h := r-1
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
  have sv : s ≤ w 0 := by simp [w]
  have read (i) : W (s+1+i) = w i := by simp [W,show ¬s+1+i ≤ s by omega]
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
    rw [mul_assoc,← pow_succ,show h+1=r by unfold h;omega]
  have room : w h ≤ 2*k := (Nat.le_mul_of_pos_right _ xp).trans (eq.le.trans b)
  have size : w h + (N+h*N+2*M) ≤ n := by
    change (8*r+12)*k*x ≤ n at hn
    unfold N M h
    unfold h at room
    unfold M at km
    linarith only [Nat.mul_le_mul_right (8*(k*x)) (Nat.sub_le r 1),hn,room,km,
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

  have bn : 4*k ≤ N := by unfold N;omega
  have start : k*w 0 ≤ M*s := by simpa [w] using Nat.mul_le_mul_right s km

  obtain ⟨l,plan⟩ := freeBank (W:=W) hk km ny bn ny sp sv start pos mono ratio big
    (fun i hi => ⟨i,by simp [W,hi]⟩) (fun i => ⟨_,(read i).symm⟩) e sum len
  let j : Fin k := ⟨0,hk⟩
  obtain ⟨_,c,Y,f,p,q,sc,count,band,all,card,_⟩ := build j le_rfl
    (fun i => .inr (Nat.zero_le (W i))) plan (univ : Finset (Fin n)) (by simpa using len)
  refine ⟨c,⟨sc,fun i => ?_⟩,?_⟩
  · rw [count,show toll 0 0 = 0 by decide];simp

  let top := s+1+h
  rw [← read h] at all
  refine ⟨fun d => Cascade.front Y f (W (top-(d-1))),?_,?_⟩
  · intro i j ij
    exact front_le (mw (by omega))
  intro d dr pd
  have le : d-1 ≤ top := by unfold top h;omega
  have sz := card _ ((mw (Nat.sub_le top (d-1))).trans_eq (read h)) (.inr (Nat.zero_le _))
  refine ⟨?_,?_,?_,?_⟩
  · rw [sz,show top-(d-1)=s+1+(h-(d-1)) by unfold top h;omega,read]
    unfold w
    rw [mul_assoc,← pow_add,show h-(d-1)+d=r by unfold h;omega]
    exact b
  · intro L pL v hv
    rw [show d=d-1+1 by omega] at hv
    have can := ordinary.mp (mem_roots.mp hv).2
    have go (i : Fin k) := can ∅ {i} (by simp) (by simpa using pL) (by simp)
    have loc : v ∈ Y := by
      by_contra out
      obtain ⟨_,_,_,g,_,t⟩ := go (p v)
      exact disjoint_left.mp t (payFirst band g out) (mem_singleton_self _)
    obtain ⟨_,_,_,g,_,t⟩ := go (q v)
    exact mem_filter.mpr ⟨loc,runWidth sc band mw all g loc
      (fun a => disjoint_left.mp t a (mem_singleton_self _)) le (Nat.zero_le _)⟩
  · intro v T P t
    rw [show d=d-1+1 by omega] at t
    exact mem_filter.mpr (narrow sc band mw all t le (Nat.zero_le _))
  intro m two large
  exact innerCut band mw all le (by omega) two


theorem upperRoots (hr : 1 ≤ r) (xp : 1 ≤ x) (fit : x^r ≤ k)
    (hn : (8*r+12)*k*x ≤ n) (e : Money k) (sum : (∑ i, e i) = n.choose 2) :
    ∃ c : Fin n → Fin n → Fin k, Matches e c ∧
      ∀ d ≤ r, 1 ≤ d → ∀ h ≥ 1, (roots c univ ∅ d h).card*x^d ≤ 2*k := by
  obtain ⟨c,mt,Z,_,ok⟩ := nestedCuts hr xp fit hn e sum
  exact ⟨c,mt,fun d dr pd h ph =>
    (Nat.mul_le_mul_right _ (card_le_card ((ok d dr pd).2.1 h ph))).trans (ok d dr pd).1⟩

end Rainbow.Packing
