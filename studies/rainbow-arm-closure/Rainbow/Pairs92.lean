import Rainbow.Relay92

/-! Equal endpoint states are impossible on two sufficiently large groups. -/

open Finset
namespace Rainbow.Ranks
open Nested
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T X Y Z : Finset V} {B D : Finset C} {c : V → V → C}
  {v w y z x : V} {b A h a t : ℕ}

omit [DecidableEq C] in
lemma singletonMap (s : X ⊆ S) : MapCap X id S 1 :=
  ⟨fun _ e => s e,fun _ => card_le_one.mpr fun _ m _ n =>
    (mem_filter.mp m).2.trans (mem_filter.mp n).2.symm⟩

set_option maxHeartbeats 1200000 in
theorem paired {U : V → Finset V} {F : V → Finset C}
    (H : Caps c S B b A) (K : Caps c S D b A)
    (tiny : ∀ i ∈ D, mass c S {i} ≤ 2*a) (hp : 1 ≤ h) (ap : 0 < a) (tp : 0 < t)
    (ar : A ≤ t*a) (budget : A ≤ a*b)
    (xs : X ⊆ S) (ys : Y ⊆ S)
    (sz : ∀ v, (U v).card ≤ h ∧ (F v).card ≤ h)
    (hit : ∀ v ∈ X, ∀ w ∈ Y, w ∉ U v → v ∉ U w →
      ∀ i, Port c S h v w i → i ∈ F v ∧ i ∈ F w)
    (wide : ∀ w ∈ Y, width h*b < (nbr c S B w).card)
    (large : ∀ v ∈ X, width h*b < (nbr c S D v).card)
    (nx : width h*t ≤ X.card) (ny : width h*a ≤ Y.card) : False := by
  classical
  have ex {L R : Finset V} : Few (L ×ˢ R) (fun e => e.2 ∈ U e.1) (L.card*h) :=
    rows fun i _ => ⟨_,(sz i).1,fun _ _ e => e⟩
  have both := mutualCost H (singletonMap xs) (singletonMap ys) F (fun v => (sz v).2) tp
    (r:=2*a) (by linarith)
  obtain ⟨P,p,cover⟩ := (both.add (ex (L:=X) (R:=Y))).add (ex (L:=Y) (R:=X)).swap
  have l (v) (hv : v ∈ X) : (Y.filter fun w => (v,w) ∉ P).card ≤ 3*a := by
    obtain ⟨T,_,g⟩ := fan K (xs hv) Subset.rfl (large _ hv)
    apply limited H K g tiny budget ((filter_subset _ _).trans ys)
      (fun w hw => lt_of_le_of_lt (Nat.mul_le_mul_right b (width_floor h)) (wide _ (mem_filter.mp hw).1))
      (fun _ _ => .inl le_rfl) le_rfl (sz v).2
    intro w hw
    obtain ⟨m,e⟩ := mem_filter.mp hw
    have out := fun q => e (cover (v,w) (mem_product.mpr ⟨hv,m⟩) q)
    refine ⟨fun eq => out (.inl (.inl (.inl eq))),F v ∩ F w,inter_subset_left,
      fun q => out (.inl (.inl (.inr (mem_inter.mp q)))),?_⟩
    intro i q
    exact mem_inter.mpr (hit v hv w m (fun j => out (.inl (.inr j))) (fun j => out (.inr j)) i q)
  have e : ((X ×ˢ Y).filter fun e => e ∉ P).card ≤ X.card*(3*a) := by
    simpa only [card_filter,sum_product,sum_const,smul_eq_mul] using sum_le_sum l
  have s : X ×ˢ Y ⊆ P ∪ ((X ×ˢ Y).filter fun e => e ∉ P) := by
    intro i hi
    by_cases a : i ∈ P
    · exact mem_union_left _ a
    exact mem_union_right _ (mem_filter.mpr ⟨hi,a⟩)
  have bnd := (card_le_card s).trans ((card_union_le ..).trans (Nat.add_le_add p e))
  rw [card_product] at bnd
  have left := Nat.mul_le_mul_right t (width_floor h)
  have right := Nat.mul_le_mul_right a (width_floor h)
  have xp : 0 < X.card := lt_of_lt_of_le (Nat.mul_pos (width_pos h) tp) nx
  linarith only [bnd,Nat.mul_le_mul_left X.card (right.trans ny),
    Nat.mul_le_mul_right Y.card (left.trans nx),
    Nat.le_mul_of_pos_right X.card ap,Nat.le_mul_of_pos_right (X.card*h) ap,
    Nat.le_mul_of_pos_right (Y.card*h) tp,Nat.zero_le (Y.card*t),
    Nat.mul_pos (Nat.mul_pos xp hp) ap]

end Rainbow.Ranks
