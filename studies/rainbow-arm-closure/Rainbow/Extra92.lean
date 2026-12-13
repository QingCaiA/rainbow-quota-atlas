import Rainbow.Mass92
import Rainbow.Relay92

/-!
An additional palette need not supply another large group of rows. It suffices
to find one fan avoiding a prescribed set of columns. Direct charges in those
columns use the true small-colour cap a. The exceptional rows and all remaining
charges may use the coarser cap b.
-/

open Finset
namespace Rainbow.Ranks
open Nested
open Long (Gate)
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T X Y : Finset V} {D : Finset C} {c : V → V → C}
  {v y : V} {b A d h r a t : ℕ} {rank : V → ℕ} {f : V → Finset C}

/-- Direct charges are bounded in each prescribed column separately. -/
lemma paid (K : Caps c S D b A) (tiny : ∀ i ∈ D, mass c S {i} ≤ 2*a)
    (xs : X ⊆ S) (ts : T ⊆ S) (size : ∀ y, (f y).card ≤ 2*h) :
    (∑ v ∈ X, (T.filter fun y => v ≠ y ∧ c v y ∈ D ∩ f y).card) ≤ T.card*(2*h*a) := by
  have e : (∑ v ∈ X, (T.filter fun y => v ≠ y ∧ c v y ∈ D ∩ f y).card) =
      ∑ y ∈ T, (X.filter fun v => v ≠ y ∧ c v y ∈ D ∩ f y).card := by
    simp only [card_filter];rw [sum_comm]
  rw [e,← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro y hy
  have sub : (X.filter fun v => v ≠ y ∧ c v y ∈ D ∩ f y) ⊆
      (D ∩ f y).biUnion fun i => nbr c S {i} y := by
    intro v hv
    obtain ⟨vx,ne,k⟩ := mem_filter.mp hv
    exact mem_biUnion.mpr ⟨_,k,mem_nbr.mpr ⟨xs vx,ne.symm,mem_singleton.mpr (K.sym ..)⟩⟩
  exact (card_le_card sub).trans ((card_biUnion_le_card_mul _ _ a fun _ hi =>
    degree_bound K.sym (ts hy) (tiny _ (mem_inter.mp hi).1)).trans
      (Nat.mul_le_mul_right _ ((card_le_card inter_subset_right).trans (size _))))

/-- Choose a completion avoiding the lower-ranked endpoint list.
This forces the edge colour into at least one endpoint list. -/
lemma listed (K : Caps c S D b A) (g : Gate c S rank f) (size : ∀ v, (f v).card ≤ 2*h)
    (v0 : v ∈ S) (hy : y ∈ nbr c S D v)
    (good : FinishAt c (nbr c S D v) v (2*h+1) y) :
    c v y ∈ f v ∨ c v y ∈ f y := by
  obtain ⟨ys,vy,_⟩ := mem_nbr.mp hy
  have one (F : Finset C) (sz : F.card ≤ 2*h) (out : c v y ∉ F) :
      ∃ x, Blade c S v (y,x) ∧ Avoid c v y x F := by
    obtain ⟨x,hx,ne,l,r,p⟩ := good {y} (insert (c v y) F)
      (by simp) ((card_insert_le ..).trans (by omega))
    obtain ⟨xs,vx,_⟩ := mem_nbr.mp hx
    simp only [mem_insert,mem_singleton,not_or] at ne l r
    exact ⟨x,⟨ys,xs,vy,vx,Ne.symm ne,Ne.symm r.1,Ne.symm l.1,p.symm⟩,out,r.2,l.2⟩
  by_contra! both
  rcases le_total (rank v) (rank y) with l|l
  · obtain ⟨x,b,k⟩ := one _ (size v) both.1
    exact k.2.2 (((g _ v0 _ ys _ b.right l b).resolve_left k.1).resolve_left k.2.1)
  obtain ⟨x,b,k⟩ := one _ (size y) both.2
  have e : Blade c S y (v,x) := ⟨v0,b.right,vy.symm,b.lr,b.vr,
    by change c y v ≠ c y x;rw [K.sym];exact b.first,
    by change c y v ≠ c v x;rw [K.sym];exact b.spokes,b.second.symm⟩
  have m := g _ ys _ v0 _ b.right l e
  rw [K.sym y v] at m
  exact k.2.1 ((m.resolve_left k.1).resolve_left k.2.2)

set_option maxHeartbeats 850000 in
/-- At least half of a large row must be charged to the prescribed
columns if the complementary columns do not support a fan. -/
lemma overflow (K : Caps c S D b A) (g : Gate c S rank f) (size : ∀ v, (f v).card ≤ 2*h)
    (v0 : v ∈ S) (high : 4*width h*b < (nbr c S D v).card)
    (few : (nbr c S D v \ T).card ≤ width h*b) :
    (nbr c S D v).card ≤ 2*(T.filter fun y => v ≠ y ∧ c v y ∈ D ∩ f y).card := by
  classical
  let N := nbr c S D v
  let P := N.filter fun y => ¬ FinishAt c N v (2*h+1) y
  let Q := T.filter fun y => v ≠ y ∧ c v y ∈ D ∩ f y
  have price : P.card ≤ 1+2*(2*h+1+(2*h+1)*b+b)+2*(2*h+1)*b :=
    bridge_bad K v0 (filter_subset _ _) (fun _ p => (mem_filter.mp p).2)
  obtain ⟨R,cost,hit⟩ := shade K v0 (Subset.refl N) (f v)
  have sub : N ⊆ (N \ T) ∪ P ∪ R ∪ Q := by
    intro y hy
    by_cases t : y ∈ T
    · by_cases r : FinishAt c N v (2*h+1) y
      · rcases listed K g size v0 hy r with e|e
        · exact mem_union_left _ (mem_union_right _ (hit _ hy e))
        exact mem_union_right _ (mem_filter.mpr ⟨t,(mem_nbr.mp hy).2.1,mem_inter.mpr
          ⟨(mem_nbr.mp hy).2.2,e⟩⟩)
      exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hy,r⟩)))
    exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨hy,t⟩)))
  have m := (card_le_card sub).trans (card_union_le ..)
  have first := card_union_le ((N \ T) ∪ P) R
  have second := card_union_le (N \ T) P
  change N.card ≤ 2*Q.card
  change 4*width h*b < N.card at high
  change (N \ T).card ≤ _ at few
  linarith only [m,first,second,price,cost,Nat.mul_le_mul_right b (size v),
    K.pos,few,high,Nat.mul_le_mul_right b (width_floor h),Nat.le_mul_of_pos_right h K.pos,
    Nat.zero_le h]

/-- The cutoff multiplier u is arbitrary. The same t and p work after
increasing the row bound from d to u*d. -/
lemma leftover {u : ℕ} (K : Caps c S D b A) (g : Gate c S rank f)
    (rk : ∀ v ∈ S, rank v < r) (size : ∀ v, (f v).card ≤ 2*h) (hp : 1 ≤ h)
    (bd : b ≤ d) (tp : 0 < t) (lim : S.card*A*t ≤ (d*b)^2) (bal : A*d ≤ t*(d*b))
    (sq : ∃ p : ℕ, b ≤ p ∧ p^2 ≤ d*b ∧ S.card^2*b ≤ p^4) (up : 1 ≤ u) :
    mass c S D ≤ cost (2*h) r * u * (d*b) +
      2 * ∑ v ∈ S.filter (fun v => u*d < (nbr c S D v).card), (nbr c S D v).card := by
  let X := S.filter fun v => u*d < (nbr c S D v).card
  let Z := S \ X
  have sub : Z ⊆ S := sdiff_subset
  have rest (v) (hv : v ∈ Z) : (nbr c Z D v).card ≤ u*d := by
    have e := mem_sdiff.mp hv
    apply (card_le_card (filter_subset_filter _ sub)).trans
    exact le_of_not_gt (fun hi => e.2 (mem_filter.mpr ⟨e.1,hi⟩))
  have du : d ≤ u*d := Nat.le_mul_of_pos_left _ up
  have zb := card_le_card sub
  obtain ⟨p,bp,pc,cp⟩ := sq
  have sm := bounded (K.sub sub Subset.rfl) (restrict_gate g sub)
    (fun v hv => rk v (sub hv)) size (by omega) rest (bd.trans du) tp
    (le_trans (by gcongr) (lim.trans (by gcongr)))
    (by linarith only [Nat.mul_le_mul_left u bal])
    ⟨p,bp,pc.trans (by gcongr),le_trans (by gcongr) cp⟩
  have e : S \ Z = X := Finset.sdiff_sdiff_eq_self (filter_subset _ _)
  have z := mass_drop K.sym D sub
  rw [e] at z
  change _ ≤ _ + 2 * ∑ x ∈ X, _
  linarith only [z,sm]

noncomputable def price (h r : ℕ) : ℕ := cost (2*h) r * (4*width h) + 8*h

/-- The actual cap for D is a, which can be much smaller than b.
The centre z may lie in T, but no column of the chosen fan does. -/
theorem anchor (K : Caps c S D b A) (g : Gate c S rank f)
    (rk : ∀ v ∈ S, rank v < r) (size : ∀ v, (f v).card ≤ 2*h) (hp : 1 ≤ h)
    (tiny : ∀ i ∈ D, mass c S {i} ≤ 2*a)
    (bd : b ≤ d) (tp : 0 < t) (lim : S.card*A*t ≤ (d*b)^2) (bal : A*d ≤ t*(d*b))
    (sq : ∃ p : ℕ, b ≤ p ∧ p^2 ≤ d*b ∧ S.card^2*b ≤ p^4) (ts : T ⊆ S)
    (big : price h r * (d*b) + price h r * (T.card*a) < mass c S D) :
    ∃ z Y, Fans c S D z Y b h ∧ ∀ y ∈ Y, y ∉ T := by
  have z := leftover K g rk size hp bd tp lim bal sq
    (show 1 ≤ 4*width h by have := width_pos h; omega)
  let X := S.filter fun v => 4*width h*d < (nbr c S D v).card
  have xs : X ⊆ S := filter_subset _ _
  by_contra! no
  have few (v) (hv : v ∈ X) : (nbr c S D v \ T).card ≤ width h*b := by
    by_contra! large
    obtain ⟨Y,ys,j⟩ := fan K (xs hv) sdiff_subset large
    obtain ⟨y,hy,e⟩ := no v Y j
    exact (mem_sdiff.mp (ys hy)).2 e
  have both := sum_le_sum (s:=X) fun v hv =>
    overflow K g size (xs hv)
      ((Nat.mul_le_mul_left _ bd).trans_lt (mem_filter.mp hv).2) (few v hv)
  rw [← mul_sum] at both
  have p := both.trans (Nat.mul_le_mul_left 2 (paid K tiny xs ts size))
  change _ ≤ _ + 2*∑ v ∈ X, (nbr c S D v).card at z
  unfold price at big
  linarith only [big,z,p,Nat.zero_le (h*d*b),Nat.zero_le (cost (2*h) r*width h*T.card*a)]

end Rainbow.Ranks
