import Rainbow.Window92

/-! If the reserved colours on all available ports meet a short list,
    almost all columns repeat a prescribed entry or use that list. -/

open Finset
namespace Rainbow.Ranks
open Nested
open Long (Clear clearOne single ink)
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T X Y Z : Finset V} {B D F : Finset C} {c : V → V → C}
  {v w y z x : V} {b d A h a t : ℕ}

noncomputable def width (h : ℕ) : ℕ := 1000*(h+1)*(h+1)

lemma width_pos (h : ℕ) : 1 ≤ width h :=
  show 0 < width h by unfold width; positivity

lemma width_floor (h : ℕ) : 100*(h+1) ≤ width h := by
  unfold width
  linarith only [Nat.zero_le h,Nat.zero_le (h*h)]

def Fans (c : V → V → C) (S : Finset V) (D : Finset C) (v : V) (Y : Finset V) (b h : ℕ) :=
  v ∈ S ∧ Y ⊆ nbr c S D v ∧ (∀ y ∈ Y, FinishAt c (nbr c S D v) v (h+4) y) ∧
    400*(h+1)*(h+1)*b < Y.card

lemma fan (K : Caps c S D b A) (hv : v ∈ S) (sub : X ⊆ nbr c S D v)
    (many : width h*b < X.card) : ∃ Y ⊆ X, Fans c S D v Y b h := by
  classical
  let T := X.filter fun y => ¬ FinishAt c (nbr c S D v) v (h+4) y
  have price : T.card ≤ 1+2*(h+4+(h+4)*b+b)+2*(h+4)*b :=
    bridge_bad K hv ((filter_subset _ _).trans sub) (fun _ p => (mem_filter.mp p).2)
  refine ⟨X \ T,sdiff_subset,hv,sdiff_subset.trans sub,
    fun y hy => of_not_not fun n => (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨(mem_sdiff.mp hy).1,n⟩),?_⟩
  rw [card_sdiff (show T ⊆ X from filter_subset _ _)]
  apply Nat.lt_sub_of_add_lt
  unfold width at many
  linarith only [many,price,K.pos,Nat.zero_le (h*h*b),
    Nat.le_mul_of_pos_right h K.pos,Nat.zero_le h]

/-- Large rows also support one whole triangle against the full budget. -/
lemma firm (H : Caps c S B b A) (hv : v ∈ S) (wide : width h*b < (nbr c S B v).card) :
    Long.Supply c S v 1 h := by
  intro U F u f v0
  obtain ⟨Y,_,g⟩ := fan H hv Subset.rfl wide
  obtain ⟨Z,p,hit⟩ := shade H hv g.2.1 F
  have many := g.2.2.2
  obtain ⟨y,hy,out⟩ := not_subset.mp (show ¬ Y ⊆ U ∪ Z from by
    intro sub
    have top := (card_le_card sub).trans (card_union_le ..)
    linarith only [many,top,u,p,Nat.mul_le_mul_right b f,H.pos,Nat.zero_le (h*h*b),
      Nat.le_mul_of_pos_right h H.pos,Nat.zero_le h])
  simp only [mem_union,not_or] at out
  exact ⟨y,leaf hv (g.2.1 hy) (g.2.2.1 y hy) (by omega) (by omega) v0 out.1
    (fun j => out.2 (hit y hy j))⟩

lemma bottleneck (H : Caps c S B b A) (K : Caps c S D d A) (g : Fans c S D v Y d h)
    (hw : w ∈ S) (vw : v ≠ w) (wide : 100*(h+1)*b < (nbr c S B w).card)
    (side : SparseSide c S Y B w b d) (db : d ≤ b)
    (miss : c v w ∉ F) (block : ∀ i, Port c S h v w i → i ∈ F) :
    Few Y (fun y => ¬(w ≠ y ∧ (c w y = c v y ∨ c w y ∈ F))) (110*(h+1)*(h+1)*d) := by
  classical
  obtain ⟨hv,sub,fin,_⟩ := g
  have no : ¬ Port c S h v w (c v w) := fun p => miss (block _ p)
  unfold Port at no
  have fail := (not_and.mp no) vw
  push_neg at fail
  obtain ⟨U,G,u,f,v0,w0,avoid,stop⟩ := fail
  let P := insert (c v w) G
  let L := fun i => Y.filter fun y => w ≠ y ∧ c w y = i ∧ c v y ≠ i
  have ps : P.card ≤ (h+1) := (card_insert_le ..).trans (by omega)
  have price : ((P \ F).biUnion L).card ≤ (h+1)*(100*(h+1)*d) := by
    refine (card_biUnion_le_card_mul _ _ (100*(h+1)*d) ?_).trans
      (Nat.mul_le_mul_right _ ((card_le_card sdiff_subset).trans ps))
    intro i hi
    by_contra! big
    exact (mem_sdiff.mp hi).2 (block i (window H K hv hw vw wide
      ((filter_subset _ _).trans sub) (fun _ p => fin _ (mem_filter.mp p).1)
      (fun _ p => (mem_filter.mp p).2) (side.cut (filter_subset _ _)) db big))
  have a : Few Y (fun y => y ∈ U) U.card := ⟨U,le_rfl,fun _ _ e => e⟩
  have l : Few Y (fun y => y ∈ (P \ F).biUnion L) ((h+1)*(100*(h+1)*d)) :=
    ⟨_,price,fun _ _ e => e⟩
  apply ((a.add (shade K hv sub P)).add l).weaken
    (show U.card+P.card*d+(h+1)*(100*(h+1)*d) ≤ 110*(h+1)*(h+1)*d by
      linarith only [u,Nat.mul_le_mul_right d ps,K.pos,Nat.zero_le (h*h*d),
        Nat.le_mul_of_pos_right h K.pos,Nat.zero_le h]) |>.imp
  intro y hy bad
  by_cases z : y ∈ U
  · exact .inl (.inl z)
  by_cases r : c v y ∈ P
  · exact .inl (.inr r)
  have ne : c v w ≠ c v y := fun e => r (mem_insert.mpr (.inl e.symm))
  have wy : w ≠ y := fun e => ne (congrArg (c v) e)
  have same : c v y ≠ c w y := fun e => bad ⟨wy,.inl e.symm⟩
  have m : c w y ∈ P := by
    by_contra out
    obtain ⟨ys,vy,_⟩ := mem_nbr.mp (sub hy)
    exact stop 1 (.inl rfl) (clearOne hv
      ⟨hw,ys,vw,vy,wy,ne,fun e => out (mem_insert.mpr (.inl e.symm)),same⟩ v0 w0 z
      ⟨avoid,fun e => r (mem_insert_of_mem e),fun e => out (mem_insert_of_mem e)⟩)
  exact .inr (mem_biUnion.mpr ⟨_,mem_sdiff.mpr ⟨m,fun e => bad ⟨wy,.inr e⟩⟩,
    mem_filter.mpr ⟨hy,wy,rfl,same⟩⟩)

lemma limited (H : Caps c S B b A) (K : Caps c S D d A) (g : Fans c S D v Y d h)
    (tiny : ∀ i ∈ D, mass c S {i} ≤ 2*a) (budget : A ≤ a*d)
    (sub : T ⊆ S) (wide : ∀ w ∈ T, 100*(h+1)*b < (nbr c S B w).card)
    (side : ∀ w ∈ T, SparseSide c S Y B w b d) (db : d ≤ b)
    (size : F.card ≤ h)
    (miss : ∀ w ∈ T, v ≠ w ∧ ∃ P ⊆ F, c v w ∉ P ∧ ∀ i, Port c S h v w i → i ∈ P) :
    T.card ≤ 3*a := by
  classical
  have cost : Few (T ×ˢ Y) (fun z => ¬(z.1 ≠ z.2 ∧
      (c z.1 z.2 = c v z.2 ∨ c z.1 z.2 ∈ F))) (T.card*(110*(h+1)*(h+1)*d)) :=
    rows fun w hw => by
      obtain ⟨ne,P,p,l,k⟩ := miss w hw
      apply (bottleneck H K g (sub hw) ne (wide _ hw) (side _ hw) db l k).imp
      exact fun _ _ n e => n ⟨e.1,e.2.imp_right (fun u => p u)⟩
  have cp : Few (Y ×ˢ T) (fun z => z.2 ≠ z.1 ∧ c z.2 z.1 = c v z.1) (Y.card*a) := by
    apply rows
    intro y hy
    obtain ⟨ys,_,e⟩ := mem_nbr.mp (g.2.1 hy)
    exact ⟨_,degree_bound H.sym ys (tiny _ e),fun w hw h =>
      mem_nbr.mpr ⟨sub hw,h.1.symm,mem_singleton.mpr ((H.sym ..).trans h.2)⟩⟩
  have fav : Few (T ×ˢ Y) (fun z => z.1 ≠ z.2 ∧ c z.1 z.2 ∈ F) (h*(2*A)) :=
    ⟨_,(mass_bound c S F A (fun i _ => H.all i)).trans (Nat.mul_le_mul_right _ size),
      fun z m e => mem_pairs.mpr ⟨sub (mem_product.mp m).1,
        (mem_nbr.mp (g.2.1 (mem_product.mp m).2)).1,e⟩⟩
  have z := (cost.add (cp.swap.add fav)).bound (by
    rintro ⟨w,y⟩ _
    by_cases k : w ≠ y ∧ (c w y = c v y ∨ c w y ∈ F)
    · exact .inr (k.2.imp (fun e => ⟨k.1,e⟩) (fun e => ⟨k.1,e⟩))
    exact .inl k)
  rw [card_product] at z
  have len := g.2.2.2
  by_contra! big
  linarith only [z,Nat.mul_le_mul_left h budget,Nat.mul_le_mul_left T.card len.le,
    Nat.mul_lt_mul_of_pos_right big (show 0 < Y.card by omega),Nat.mul_le_mul_left a len.le,
    Nat.zero_le (a*d),Nat.zero_le (h*a*d),Nat.zero_le (h*h*a*d)]

end Rainbow.Ranks
