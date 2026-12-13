import Rainbow.Reservoir
import Rainbow.DeepUpper
import Rainbow.Clearing

open Finset
namespace Rainbow.Cascade
open Long Nested Cuts Packing
variable {k z u v s a h x N M H n : ℕ} {w W : ℕ → ℕ}

set_option maxHeartbeats 1500000 in
theorem freeRows (U : Finset ℕ) (d : ℕ → ℕ) (b c q : ℕ → Fin k)
    (allowed : ∀ t ≤ s, ∃ i, t = w i) (fit : s ≤ u)
    (size : ∀ i ∈ U, s-d i ≤ d i ∧ d i ≤ s)
    (bound : ∀ i ∈ U, d i ≤ a)
    (price : M+s+1 = 2*(u+z+U.card))
    {f : Money k} (p : Ledger w u v 0 a z f) :
    ∃ l, (∀ t, t ≤ a → (∀ i ∈ U, t ≤ s-d i) → t ≤ l) ∧
      Ledger w u v 0 l (z+2*U.card) (fun t => f t +
        (∑ i ∈ U, ((if t=b i then d i else 0) + (if t=c i then s-d i else 0))) +
        ∑ i ∈ U, if t=q i then M else 0) := by
  induction U using Finset.strongInductionOn generalizing z a f with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl|ne
    · exact ⟨a,fun _ l _ => l,by simpa using p⟩
    obtain ⟨i,hi,great⟩ := exists_max_image U d ne
    let T := U.erase i
    have sub : T ⊆ U := erase_subset ..
    have len : T.card+1 = U.card := card_erase_add_one hi
    have di := size i hi
    have p' := p.step (bound i hi) (allowed _ di.2) (b i) (q i)
    obtain ⟨l,lo,p''⟩ := ih T (erase_ssubset hi) (fun _ e => size _ (sub e))
      (fun _ e => great _ (sub e)) (by omega) p'
    have lt : s-d i ≤ l := by
      apply lo _ di.1
      intro j hj
      exact Nat.sub_le_sub_left (great j (sub hj)) _
    have added := p''.step lt (allowed _ (Nat.sub_le ..)) (c i) (q i)
    refine ⟨s-d i,fun _ _ ht => ht i hi,?_⟩
    rw [show z+2*U.card=z+1+2*T.card+1 by omega]
    convert added using 1
    funext t
    rw [← sum_erase_add U _ hi,← sum_erase_add U (fun i => if t=q i then M else 0) hi]
    unfold T at *
    by_cases tq : t=q i <;> simp only [tq,if_true,if_false] <;> omega


set_option maxHeartbeats 1200000 in
theorem freeBank (hk : 1 ≤ k) (km : k ≤ M) (mx : 8*M ≤ x)
    (bn : 4*k ≤ N) (nx : N ≤ x) (sp : 0 < s) (sv : s ≤ w 0)
    (start : k*w 0 ≤ M*s) (pos : ∀ i, 0 < w i) (mono : Monotone w)
    (ratio : ∀ i, k*w (i+1) ≤ N*w i) (big : k*k ≤ x*w h)
    (allow : ∀ t ≤ s, ∃ i, t = W i) (inc : ∀ i, ∃ j, w i = W j)
    (e : Money k) (sum : (∑ i, e i) = edges n)
    (len : n = w h+(x+h*N+2*M)) :
    ∃ l, Ledger W (w h) 0 0 l (x+h*N+2*M) e := by
  let z := x+h*N
  let a := 2*(w h+z+M) - (s+1)
  have vu := mono (Nat.zero_le h)
  have eq : a+s+1 = 2*(w h+z+M) := by unfold a;omega
  let U := range M
  have card : U.card = M := card_range _
  have cost : (∑ i,e i) = (edges (w h+z)+M*s)+U.card*a := by
    rw [sum,card,len]
    unfold z at *
    linarith only [twice (w h+(x+h*N+2*M)),twice (w h+(x+h*N)),congrArg (fun y => M*y) eq]
  have money : k*a ≤ edges (w h+z)+M*s := by
    have zz : 8*M ≤ z := by unfold z;omega
    have sh := sv.trans vu
    have a1 := capital hk (le_refl s) sh km zz eq
    have a2 := cross s (w h-s)
    rw [Nat.add_sub_of_le sh] at a2
    unfold seed bill at a1
    rw [Nat.sub_self,show edges 0=0 by decide] at a1
    rw [cross]
    linarith only [a1,a2,Nat.zero_le (edges s)]
  obtain ⟨f,q,all,paid⟩ := prepay hk U e cost money
  obtain ⟨d,g,ld,sg,fg⟩ := payCore hk bn nx start pos mono ratio big f all
  obtain ⟨t,b,c,ts,gs⟩ := splitPieces hk sp U g (by rw [card,sg])
    (by rw [card];exact (card_le_univ _).trans (by simpa))
  obtain ⟨l,_,rows⟩ := freeRows U t b c q allow (sv.trans vu) ts
    (fun i hi => (ts i hi).2.trans sv) (M:=a) (by rw [card];exact eq) (allowMore ld inc)
  rw [card] at rows
  refine ⟨l,?_⟩
  convert rows using 1
  funext i
  rw [paid,fg,gs]

end Rainbow.Cascade

namespace Rainbow.Packing
open Cascade Nested Long Cuts
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {c : V → V → C} {Y S T : Finset V} {Q : Finset C} {w : ℕ → ℕ}
  {a : V → ℕ} {p q : V → C} {j : C} {u v z : V}
  {d m h k n N L baseSize : ℕ}

lemma payFirst (tier : Bands c S Y w baseSize a j q p)
    (g : Run c S (m+1) u z T Q) (out : u ∉ Y) : p u ∈ Q := by
  cases g with
  | @step _ _ v x _ _ _ hu b _ _ _ _ =>
    apply mem_union_left
    rcases tier.out _ hu out _ _ b with e|e
    · rw [← e];exact mem_insert_self ..
    rw [← e];exact mem_insert_of_mem (mem_insert_self ..)

lemma nextJoint (sym : ∀ u v, c u v = c v u) (tier : Bands c S Y w baseSize a j q p)
    (hu : u ∈ S) {x : V} (b : Blade c S u (v,x))
    (g : Run c S (m+1) v z T Q) (dis : Disjoint (ink c u v x) Q) : v ∈ Y := by
  by_contra out
  have h : Blade c S v (u,x) :=
    ⟨hu,b.right,b.vl.symm,b.lr,b.vr,by change c v u ≠ c v x;rw [sym];exact b.first,
      by change c v u ≠ c u x;rw [sym];exact b.spokes,b.second.symm⟩
  apply disjoint_left.mp dis _ (payFirst tier g out)
  rcases tier.out _ b.left out _ _ h with e|e
  · change c v u = _ at e
    simp [ink,← e,sym v u]
  change c v x = _ at e
  simp [ink,← e]

theorem runWidth (sym : ∀ u v, c u v = c v u) (tier : Bands c S Y w baseSize a j q p)
    (mono : Monotone w) (all : ∀ y ∈ Y, a y < w h)
    (g : Run c S (m+1) u z T Q) (loc : u ∈ Y) (skip : q u ∉ Q) (le : m ≤ h) (base : baseSize ≤ w (h-m)) :
    a u < w (h-m) := by
  induction m generalizing u T Q with
  | zero => simpa using all _ loc
  | succ m ih =>
    cases g with
    | @step _ _ v x _ _ _ hu b tail _ _ dis =>
      have hv := nextJoint sym tier hu b tail dis
      have live := tier.hub _ loc _ hv _ b
      have notPaid : c u v ≠ q u :=
        fun e => skip (mem_union_left _ (show q u ∈ ink c u v x by rw [← e];exact mem_insert_self ..))
      rcases live with ⟨bad,_⟩|⟨l,lo,hi,eq⟩|⟨_,_,_,eq⟩
      · omega
      · by_cases low : a u < baseSize
        · exact low.trans_le base
        have order : a u < a v := lo.trans_le hi
        rw [if_neg (by omega : ¬ a v < baseSize)] at eq
        have inside : q v ∈ ink c u v x := by rw [← eq];exact mem_insert_self ..
        have bound := ih tail hv (disjoint_left.mp dis inside) (by omega) (base.trans (mono (by omega)))
        have lt : l < h-m := lt_of_not_ge (fun e => (not_lt_of_ge (mono e)) (hi.trans_lt bound))
        exact lo.trans_le (mono (by omega))
      by_cases low : a u < baseSize
      · exact low.trans_le base
      exact (notPaid (eq.trans (if_neg low))).elim

theorem populationBound (sym : ∀ u v, c u v = c v u) (tier : Bands c S Y w 0 a j q p)
    (mono : Monotone w) (all : ∀ y ∈ Y, a y < w h)
    (card : ∀ l ≤ w h, (front Y a l).card = l)
    (le : m ≤ h) (budget : 1 ≤ L) :
    (roots c S ∅ (m+1) L).card ≤ w (h-m) := by
  have sub : roots c S ∅ (m+1) L ⊆ front Y a (w (h-m)) := by
    intro u hu
    have can := ordinary.mp (mem_roots.mp hu).2
    have go (i : C) := can ∅ {i} (by simp) (by simpa using budget) (by simp)
    have loc : u ∈ Y := by
      by_contra out
      obtain ⟨_,_,_,g,_,d⟩ := go (p u)
      exact disjoint_left.mp d (payFirst tier g out) (mem_singleton_self _)
    obtain ⟨_,_,_,g,_,d⟩ := go (q u)
    exact mem_filter.mpr ⟨loc,runWidth sym tier mono all g loc
      (fun a => disjoint_left.mp d a (mem_singleton_self _)) le (Nat.zero_le _)⟩
  exact (card_le_card sub).trans_eq (card _ (mono (Nat.sub_le ..)))

end Rainbow.Packing
