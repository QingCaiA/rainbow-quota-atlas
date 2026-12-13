import Rainbow.Supply100

/-! Upper bounds for all robust root populations in a single realization.
Here the centre prepayment is zero. -/
open Finset
namespace Rainbow.Substitution
open Cascade Nested Long Cuts Ranks
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {c : V → V → C} {Y S T : Finset V} {Q : Finset C} {w : ℕ → ℕ}
  {a : V → ℕ} {p q : V → C} {j : C} {u v z : V}
  {d m h k n N L : ℕ}

lemma payFirst (tier : Bands c S Y w 0 a j q p)
    (g : Run c S (m+1) u z T Q) (out : u ∉ Y) : p u ∈ Q := by
  cases g with
  | @step _ _ v x _ _ _ hu b _ _ _ _ =>
    apply mem_union_left
    rcases tier.out _ hu out _ _ b with e|e
    · rw [← e];exact mem_insert_self ..
    rw [← e];exact mem_insert_of_mem (mem_insert_self ..)

lemma nextJoint (sym : ∀ u v, c u v = c v u) (tier : Bands c S Y w 0 a j q p)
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

theorem runWidth (sym : ∀ u v, c u v = c v u) (tier : Bands c S Y w 0 a j q p)
    (mono : Monotone w) (all : ∀ y ∈ Y, a y < w h)
    (g : Run c S (m+1) u z T Q) (loc : u ∈ Y) (skip : q u ∉ Q) (le : m ≤ h) :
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
      · rw [if_neg (Nat.not_lt_zero _)] at eq
        have inside : q v ∈ ink c u v x := by rw [← eq];exact mem_insert_self ..
        have bound := ih tail hv (disjoint_left.mp dis inside) (by omega)
        have lt : l < h-m := lt_of_not_ge (fun e => (not_lt_of_ge (mono e)) (hi.trans_lt bound))
        exact lo.trans_le (mono (by omega))
      exact (notPaid (eq.trans (if_neg (Nat.not_lt_zero _)))).elim

theorem populationBound (sym : ∀ u v, c u v = c v u) (tier : Bands c S Y w 0 a j q p)
    (mono : Monotone w) (all : ∀ y ∈ Y, a y < w h)
    (card : ∀ l ≤ w h, (front Y a l).card = l)
    (le : m ≤ h) (budget : 1 ≤ L) :
    (EvenScale.centres c S (m+1) L).card ≤ w (h-m) := by
  have sub : EvenScale.centres c S (m+1) L ⊆ front Y a (w (h-m)) := by
    intro u hu
    have can := (EvenScale.mem_centres.mp hu).2
    have go (i : C) := can ∅ {i} (by simp) (by simpa using budget) (by simp)
    have loc : u ∈ Y := by
      by_contra out
      obtain ⟨_,_,_,g,_,d⟩ := go (p u)
      exact disjoint_left.mp d (payFirst tier g out) (mem_singleton_self _)
    obtain ⟨_,_,_,g,_,d⟩ := go (q u)
    exact mem_filter.mpr ⟨loc,runWidth sym tier mono all g loc
      (fun a => disjoint_left.mp d a (mem_singleton_self _)) le⟩
  exact (card_le_card sub).trans_eq (card _ (mono (Nat.sub_le ..)))

theorem emptySquare (hk : 1 ≤ k) (hh : 1 ≤ h) (mono : Monotone w) (start : w 0 = 1)
    (bn : 4*k ≤ N) (ratio : ∀ i, k*w (i+1) ≤ N*w i)
    (big : k*k ≤ N*w h) (fit : w h + h*N + N ≤ n)
    (e : Fin k → ℕ) (he : (∑ i, e i) = n.choose 2) :
    ∃ c : Fin n → Fin n → Fin k, Matches e c ∧
      ∀ m ≤ h, ∀ L ≥ 1, (EvenScale.centres c univ (m+1) L).card ≤ w (h-m) := by
  let x := n-(w h+h*N)
  have grow : N ≤ x := by unfold x;omega
  have eq : n = w h+(x+h*N) := by unfold x;omega
  have split : (∑ i,e i) = Long.seed (w h) 0 0 + bill (w h) (x+h*N) := by
    rw [he]
    change edges n = _
    rw [eq,cross,Long.seed,bill,bill]
    simp only [Nat.sub_zero,mul_zero,zero_add,show edges 0=0 by decide]
    ring
  have pl := payments hk bn grow start mono ratio (by omega : h ≠ 0) (Nat.zero_le _) (big.trans
    (Nat.mul_le_mul_right _ grow)) e split
  let j : Fin k := ⟨0,hk⟩
  obtain ⟨_,c,Y,a,p,q,sc,count,b,all,card,_⟩ := build j le_rfl
    (fun i => le_total (w i) 0) pl (univ : Finset (Fin n)) (by simpa using eq)
  refine ⟨c,⟨sc,fun i => ?_⟩,fun m le L hl => populationBound sc b mono all
    (fun l d => card l d (.inr (Nat.zero_le _))) le hl⟩
  rw [count,show toll 0 0 = 0 by decide]
  simp

end Rainbow.Substitution
