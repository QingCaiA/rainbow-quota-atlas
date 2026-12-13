import Rainbow.Compare92

/-!
Exclude the two one-sided failures separately. For the remaining pairs both endpoints
list the edge colour, so the double-incidence estimate applies.
-/

open Finset
namespace Rainbow.Ranks
open Nested
open Long (Gate)
variable {I V C : Type*} [DecidableEq V] [DecidableEq C]
  {E : Finset I} {x y : I → V} {S T R : Finset V} {B D : Finset C}
  {c : V → V → C} {F : V → Finset C} {r : V → ℕ} {b A d q L t σ : ℕ}
set_option maxHeartbeats 850000 in
lemma direct (H : Caps c S B b A) (a : MapCap E x S d) (g : MapCap E y S d)
    (edge : ∀ i ∈ E, x i ≠ y i ∧ c (x i) (y i) ∈ B)
    (h : Gate c S r F) (size : ∀ v, (F v).card ≤ (σ+1))
    (obs : ∀ w ∈ S, Few E (fun i => ¬Hit c F w (x i) ∧ ¬Hit c F w (y i)) (11000000*(σ+1)*(d*b)))
    (bd : b ≤ d) (ca : Cheap σ c E x y (d*b))
    (T : Finset I) (t : T ⊆ E)
    (same : ∀ i ∈ T, ∀ j ∈ T, r (x i) ≤ r (x j))
    (free : ∀ i ∈ T, c (x i) (y i) ∉ F (x i)) :
    T.card ≤ 100000000*(σ+1)*(d*b) := by
  have ob (w) (hw : w ∈ S) : Few T (fun i => ¬Hit c F w (x i) ∧ ¬Hit c F w (y i)) (11000000*(σ+1)*(d*b)) := by
    obtain ⟨X,u,k⟩ := obs w hw
    exact ⟨X,u,fun i e => k i (t e)⟩
  have z {flag : Prop} := compareAt (flag:=flag) H (a.rest t) (g.rest t) (fun i e => (edge i (t e)).2) size ob bd (ca.rest t)
  have cost := (z (flag:=True) x (a.rest t) (fun _ => rfl)).add (z (flag:=False) y (g.rest t) False.elim)
  have all := (cost.add cost.swap).bound (by
    rintro ⟨i,j⟩ p
    obtain ⟨u,v⟩ := mem_product.mp p
    by_contra! bad
    simp only [not_or] at bad
    have e := excluded H.sym h (a.sub _ (t u)) (g.sub _ (t u)) (a.sub _ (t v))
      (edge _ (t u)).1 (same _ u _ v) (free _ u) bad.1.1 bad.1.2 bad.2.1 bad.2.2
    have f := excluded H.sym h (a.sub _ (t v)) (g.sub _ (t v)) (a.sub _ (t u))
      (edge _ (t v)).1 (same _ v _ u) (free _ v) bad.2.1 bad.2.2 bad.1.1 bad.1.2
    exact bad.1.1 (.inr (.inl (.inr ⟨e,(H.sym ..) ▸ f⟩))))
  rw [card_product] at all
  by_contra! big
  have pos : 0 < d*b := Nat.mul_pos (H.pos.trans bd) H.pos
  linarith only [all,Nat.zero_le (((σ+1)*(d*b))^2),
    Nat.mul_lt_mul_of_pos_right big (show 0 < (σ+1)*(d*b) by positivity),
    Nat.mul_lt_mul_of_pos_left big (by omega : 0 < T.card)]


set_option maxHeartbeats 900000 in
lemma fixedRanks (H : Caps c S B b A) (ax : MapCap E x S d) (ay : MapCap E y S d)
    (inj : Set.InjOn (fun i => (x i,y i)) ↑E)
    (edge : ∀ i ∈ E, x i ≠ y i ∧ c (x i) (y i) ∈ B)
    (h : Gate c S r F) (size : ∀ v, (F v).card ≤ σ)
    (row : ∀ v ∈ S, (nbr c S B v).card ≤ d)
    (bd : b ≤ d) (tp : 0 < t) (lim : S.card*A*t ≤ (d*b)^2) (bal : A*d ≤ t*(d*b))
    (sq : ∃ p : ℕ, b ≤ p ∧ p^2 ≤ d*b ∧ S.card^2*b ≤ p^4)
    (top : ∀ u ∈ S, ∀ i ∈ E, r u ≤ r (x i))
    (same : ∀ i ∈ E, ∀ j ∈ E, r (y i) ≤ r (y j)) :
    E.card ≤ 10000000000*(σ+1)*(d*b) := by
  classical
  by_contra! big
  obtain ⟨U,u,us⟩ := exists_subset_card_eq big.le
  obtain ⟨G,g,gs,cg⟩ := thin H (ax.rest u) (ay.rest u) (inj.mono u) tp lim bal us.le
  have ge := g.trans u
  obtain ⟨P,p,ps,cy⟩ := thin H (ay.rest ge) (ax.rest ge)
    (fun _ a _ e l => inj (ge a) (ge e) (congrArg Prod.swap l)) tp lim bal
    ((card_le_card g).trans us.le)
  have pe := p.trans ge
  have cx := cg.rest p
  have count := (card_le_card (p.trans g)).trans us.le
  have ab : A ≤ d*b := H.sq.trans (by rw [pow_two];exact Nat.mul_le_mul_right b bd)
  have obs (w : V) : ∃ Z : Finset C, F w ⊆ Z ∧ Z.card ≤ (σ+1) ∧ (w ∈ S →
      Few P (fun i => w ≠ x i ∧ w ≠ y i ∧ c w (x i) ∉ Z ∧ c w (y i) ∉ Z) (11000000*(σ+1)*(d*b))) := by
    by_cases ws : w ∈ S
    · obtain ⟨Z,l,k,bound⟩ := scan H (ax.rest pe) (ay.rest pe) (inj.mono pe)
        (fun _ m => edge _ (pe m)) h size cx cy count w ws (fun _ m => top _ ws _ (pe m)) (row w ws)
      exact ⟨Z,l,k,fun _ => bound.weaken (by
        linarith only [Nat.mul_le_mul_left σ ab,Nat.zero_le (σ*d*b),Nat.zero_le (d*b)])⟩
    exact ⟨F w,Subset.rfl,(size w).trans (Nat.le_succ _),fun hw => (ws hw).elim⟩
  choose D subD ds each using obs
  have gate : Gate c S r D := fun v hv w hw z hz l blade =>
    (h v hv w hw z hz l blade).imp (fun e => subD v e)
      (fun e => e.imp (fun a => subD v a) (fun a => subD v a))
  have hit (w) (hw : w ∈ S) : Few P (fun i => ¬Hit c D w (x i) ∧ ¬Hit c D w (y i)) (11000000*(σ+1)*(d*b)) := by
    apply (each w hw).imp
    simp only [Hit,not_or,ne_eq]
    tauto
  let L := P.filter fun i => c (x i) (y i) ∉ D (x i)
  let R := P.filter fun i => c (y i) (x i) ∉ D (y i)
  let Q := P.filter fun i => c (x i) (y i) ∈ D (x i) ∧ c (x i) (y i) ∈ D (y i)
  have l : L.card ≤ 100000000*(σ+1)*(d*b) := direct H (ax.rest pe) (ay.rest pe)
    (fun _ m => edge _ (pe m)) gate ds hit bd cx L (filter_subset _ _)
    (fun _ m _ n => top _ (ax.sub _ (pe (mem_filter.mp m).1)) _ (pe (mem_filter.mp n).1))
    (fun _ e => (mem_filter.mp e).2)
  have rr := direct H (ay.rest pe) (ax.rest pe)
    (fun i e => ⟨(edge _ (pe e)).1.symm,by rw [H.sym];exact (edge _ (pe e)).2⟩) gate ds
    (fun w hw => (hit w hw).imp (fun _ _ e => e.symm)) bd cy R (filter_subset _ _)
    (fun _ m _ n => same _ (pe (mem_filter.mp m).1) _ (pe (mem_filter.mp n).1))
    (fun _ e => (mem_filter.mp e).2)
  obtain ⟨p0,b0,bb0,sq0⟩ := sq
  have H0 : Caps c S B p0 A := ⟨H.sym,H.pos.trans b0,H.sq.trans (Nat.pow_le_pow_left b0 2),H.all,
    fun i hi => (H.small i hi).trans (Nat.mul_le_mul_left _ b0)⟩
  have qq : Q.card ≤ 4*(σ+1)*p0^2 := by
    apply le_trans _ (double_bound H0 ds H.small sq0)
    apply card_le_card_of_injOn (fun i => (x i,y i)) _ (inj.mono ((filter_subset _ P).trans pe))
    intro i hi
    obtain ⟨m,a⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_pairs.mpr ⟨ax.sub _ (pe m),ay.sub _ (pe m),edge _ (pe m)⟩,a⟩
  have incl : P ⊆ L ∪ R ∪ Q := by
    intro i hi
    by_cases j : c (x i) (y i) ∈ D (x i)
    · by_cases k : c (x i) (y i) ∈ D (y i)
      · exact mem_union_right _ (mem_filter.mpr ⟨hi,j,k⟩)
      rw [H.sym] at k
      exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hi,k⟩))
    exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hi,j⟩))
  have bp : 0 < d*b := Nat.mul_pos (H.pos.trans bd) H.pos
  have q1 := card_le_card incl
  have q2 := card_union_le (L ∪ R) Q
  have q3 := card_union_le L R
  linarith only [gs,ps,us,q1,q2,q3,l,rr,qq,Nat.mul_le_mul_left (σ+1) bb0,
    Nat.mul_pos (Nat.succ_pos σ) bp]

end Rainbow.Ranks
