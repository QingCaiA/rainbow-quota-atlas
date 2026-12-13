import Rainbow.Run

/-! The one- or two-triangle port and the rectangle count at arbitrary budget.
    A second way to bound reflections allows the anchor palette to be finer. -/

open Finset
namespace Rainbow.Ranks
open Nested
open Long (Clear clearOne single ink)
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T X Y Z : Finset V} {B D F : Finset C} {c : V → V → C}
  {v w y z x : V} {b d A h a t : ℕ}

def Port (c : V → V → C) (S : Finset V) (h : ℕ) (v w : V) (i : C) :=
  v ≠ w ∧ ∀ U : Finset V, ∀ F : Finset C, U.card ≤ h → F.card ≤ h →
    v ∉ U → w ∉ U → i ∉ F → ∃ n, (n=1 ∨ n=2) ∧ Clear c S n v w U F

lemma Port.reverse {i : C} (sc : ∀ u v, c u v = c v u) (p : Port c S h v w i) :
    Port c S h w v i := by
  refine ⟨p.1.symm,fun U F a b h g e => ?_⟩
  obtain ⟨n,l,d⟩ := p.2 U F a b g h e
  exact ⟨n,l,d.reverse sc⟩

lemma shade (H : Caps c S B b A) (hv : v ∈ S) (sub : Y ⊆ nbr c S B v)
    (F : Finset C) : Few Y (fun y => c v y ∈ F) (F.card*b) := by
  refine ⟨(F ∩ B).biUnion fun i => nbr c S {i} v,
    (card_biUnion_le_card_mul _ _ b fun j hj =>
      degree_bound H.sym hv (H.small _ (mem_inter.mp hj).2)).trans
       (Nat.mul_le_mul_right _ (card_le_card inter_subset_left)),?_⟩
  intro y hy p
  obtain ⟨ys,ne,e⟩ := mem_nbr.mp (sub hy)
  exact mem_biUnion.mpr ⟨_,mem_inter.mpr ⟨p,e⟩,mem_nbr.mpr ⟨ys,ne,mem_singleton_self _⟩⟩

lemma leaf (hv : v ∈ S) (sub : y ∈ nbr c S D v)
    (fin : FinishAt c (nbr c S D v) v (h+4) y)
    (u : X.card ≤ h+3) (f : F.card ≤ h+3)
    (v0 : v ∉ X) (y0 : y ∉ X) (out : c v y ∉ F) : Clear c S 1 v y X F := by
  obtain ⟨z,hz,ne,l,r,p⟩ := fin (insert y X) (insert (c v y) F)
    ((card_insert_le ..).trans (by omega)) ((card_insert_le ..).trans (by omega))
  obtain ⟨zs,vz,_⟩ := mem_nbr.mp hz
  obtain ⟨ys,vy,_⟩ := mem_nbr.mp sub
  simp only [mem_insert,not_or] at ne l r
  exact clearOne hv ⟨ys,zs,vy,vz,Ne.symm ne.1,Ne.symm r.1,Ne.symm l.1,p.symm⟩ v0 y0 ne.2 ⟨out,r.2,l.2⟩

lemma twoSteps (sc : ∀ u v, c u v = c v u)
    (hv : v ∈ S) (hw : w ∈ S) (sub : y ∈ nbr c S D v)
    (fin : FinishAt c (nbr c S D v) v (h+4) y) (vw : v ≠ w)
    (u : X.card ≤ h) (f : F.card ≤ h)
    (v0 : v ∉ X) (w0 : w ∉ X) (y0 : y ∉ X) (z0 : z ∉ X)
    (b : Blade c S w (y,z)) (clean : Avoid c w y z F) (vz : v ≠ z)
    (out : c v y ∉ F) (l : c v y ≠ c w y) (g : c v y ≠ c w z) (t : c v y ≠ c y z) :
    Clear c S 2 v w X F := by
  have p := single hw b
  let T : Finset V := insert w (insert z {y})
  let P := ink c w y z
  have tc : T.card ≤ 3 := ChainRate.three_colours ..
  have pc : P.card ≤ 3 := ChainRate.three_colours ..
  have a : Disjoint T X := by simp [T,w0,z0,y0]
  have k : Disjoint P F := by simpa [P,ink,Avoid] using clean
  have s := leaf hv sub fin (X:=T.erase y ∪ X) (F:=P ∪ F)
    ((card_union_le ..).trans ((Nat.add_le_add_right (card_erase_le ..) _).trans (by omega)))
    ((card_union_le ..).trans (by omega)) (by simp [T,vw,vz,(mem_nbr.mp sub).2.1,v0])
    (by simp [y0]) (by simp [P,ink,out,l,g,t])
  exact (Long.Clear.join p (s.reverse sc) a k).reverse sc

def SparseSide (c : V → V → C) (S Y : Finset V) (B : Finset C) (w : V) (b d : ℕ) :=
  b ≤ d ∨ ∀ y ∈ Y, 4*(nbr c S B y).card ≤ (nbr c S B w).card

lemma SparseSide.cut (h : SparseSide c S Y B w b d) (s : T ⊆ Y) :
    SparseSide c S T B w b d :=
  h.imp_right fun f _ m => f _ (s m)

lemma reflected (H : Caps c S B b A) (ys : Y ⊆ S) (p : SparseSide c S Y B w b d)
    (large : 4*d < Y.card) :
    Few (Y ×ˢ nbr c S B w) (fun a => a.1 ≠ a.2 ∧ c a.1 a.2 = c w a.2)
      ((Y.card*(nbr c S B w).card)/4) := by
  let Z := nbr c S B w
  rcases p with l|s
  · have e : Few (Z ×ˢ Y) (fun a => a.2 ≠ a.1 ∧ c a.2 a.1 = c w a.1) (Z.card*b) := by
      apply rows
      intro z hz
      obtain ⟨zs,_,col⟩ := mem_nbr.mp hz
      refine ⟨_,degree_bound H.sym zs (H.small _ col),?_⟩
      exact fun y hy a => mem_nbr.mpr ⟨ys hy,a.1.symm,mem_singleton.mpr ((H.sym ..).trans a.2)⟩
    apply e.swap.weaken
    apply (Nat.le_div_iff_mul_le (by decide : 0<4)).mpr
    change Z.card*b*4 ≤ Y.card*Z.card
    linarith only [Nat.mul_le_mul_left Z.card (by omega : 4*b ≤ Y.card)]
  have e : Few (Y ×ˢ Z) (fun a => a.1 ≠ a.2 ∧ c a.1 a.2 = c w a.2) (Y.card*(Z.card/4)) := by
    apply rows
    intro y hy
    refine ⟨nbr c S B y,(Nat.le_div_iff_mul_le (by decide : 0<4)).mpr (by rw [mul_comm];exact s y hy),?_⟩
    exact fun z hz a => mem_nbr.mpr ⟨(mem_nbr.mp hz).1,a.1,by rw [a.2];exact (mem_nbr.mp hz).2.2⟩
  apply e.weaken
  rw [Nat.le_div_iff_mul_le (by decide : 0<4),mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)

set_option maxHeartbeats 1200000 in
lemma window {i : C} (H : Caps c S B b A) (K : Caps c S D d A)
    (hv : v ∈ S) (hw : w ∈ S) (vw : v ≠ w)
    (wide : 100*(h+1)*b < (nbr c S B w).card)
    (sub : Y ⊆ nbr c S D v) (fin : ∀ y ∈ Y, FinishAt c (nbr c S D v) v (h+4) y)
    (fixed : ∀ y ∈ Y, w ≠ y ∧ c w y = i ∧ c v y ≠ i)
    (side : SparseSide c S Y B w b d) (db : d ≤ b)
    (large : 100*(h+1)*d < Y.card) : Port c S h v w i := by
  classical
  refine ⟨vw,?_⟩
  intro U F u f v0 w0 i0
  let Z := nbr c S B w
  have ys : Y ⊆ S := fun _ m => (mem_nbr.mp (sub m)).1
  have zs : Z ⊆ S := filter_subset _ _
  have dp := K.pos
  have ref := reflected H ys side (by linarith only [large,Nat.zero_le (h*d),dp])
  have bp := H.pos
  change 100*(h+1)*b < Z.card at wide
  have lc : Few (Y ×ˢ Z) (fun p => p.2 ∈ U ∨ p.2 = p.1 ∨ p.2 = v ∨
      c w p.2 ∈ insert i (insert (c v p.1) F) ∨
      (p.1 ≠ p.2 ∧ c p.1 p.2 = c v p.1)) (Y.card*(6*(h+1)*b)) := by
    apply rows
    intro y hy
    have a : Few Z (fun z => z ∈ U) U.card := ⟨U,le_rfl,fun _ _ e => e⟩
    have l : Few Z (fun z => z=y) 1 := ⟨{y},by simp,fun _ _ => mem_singleton.mpr⟩
    have k : Few Z (fun z => z=v) 1 := ⟨{v},by simp,fun _ _ => mem_singleton.mpr⟩
    have m := shade H hw (Subset.refl Z) (insert i (insert (c v y) F))
    have r : Few Z (fun z => y ≠ z ∧ c y z = c v y) d :=
      ⟨_,degree_bound K.sym (ys hy) (K.small _ (mem_nbr.mp (sub hy)).2.2),
       fun z hz e => mem_nbr.mpr ⟨zs hz,e.1,mem_singleton.mpr e.2⟩⟩
    have len : (insert i (insert (c v y) F)).card ≤ h+2 :=
      (card_insert_le ..).trans (by have := card_insert_le (c v y) F;omega)
    exact (a.add (l.add (k.add (m.add r)))).weaken (by
      linarith only [u,Nat.mul_le_mul_right b len,bp,db,
        Nat.le_mul_of_pos_right h bp,Nat.zero_le h])
  have rc : Few (Z ×ˢ Y) (fun p => p.2 ∈ U ∨ c v p.2 ∈ F) (Z.card*(2*(h+1)*d)) := by
    apply rows
    intro _ _
    have a : Few Y (fun y => y ∈ U) U.card := ⟨U,le_rfl,fun _ _ e => e⟩
    exact (a.add (shade K hv sub F)).weaken (by
      linarith only [u,Nat.mul_le_mul_right d f,dp,Nat.le_mul_of_pos_right h dp,Nat.zero_le h])
  have cc : Few (Y ×ˢ Z) (fun p => p.1 ≠ p.2 ∧ c p.1 p.2 ∈ insert i F) ((h+1)*(2*A)) :=
    ⟨_,(mass_bound c S (insert i F) A (fun j _ => H.all j)).trans
      (Nat.mul_le_mul_right _ ((card_insert_le ..).trans (by omega))),
      fun p m e => mem_pairs.mpr ⟨ys (mem_product.mp m).1,zs (mem_product.mp m).2,e⟩⟩
  refine ⟨2,.inr rfl,?_⟩
  by_contra fail
  have z := (((lc.add rc.swap).add cc).add ref).bound (by
    rintro ⟨y,z⟩ m
    obtain ⟨hy,hz⟩ := mem_product.mp m
    by_contra bad
    simp only [not_or,mem_insert] at bad
    obtain ⟨⟨⟨⟨zu,zy,zv,⟨wi,wy',wf⟩,yzv⟩,yu,yf⟩,yzf⟩,rep⟩ := bad
    have yz := Ne.symm zy
    obtain ⟨wy,eq,ne⟩ := fixed _ hy
    have diff : c y z ≠ i := fun e => yzf ⟨yz,.inl e⟩
    have h : c w z ≠ c y z := fun e => rep ⟨yz,e.symm⟩
    exact fail (twoSteps H.sym hv hw (sub hy) (fin _ hy) vw u f v0 w0 yu zu
      ⟨ys hy,zs hz,wy,(mem_nbr.mp hz).2.1,yz,by rw [eq];exact Ne.symm wi,by rw [eq];exact diff.symm,h⟩
      ⟨by rwa [eq],wf,fun e => yzf ⟨yz,.inr e⟩⟩ (Ne.symm zv) yf (by rwa [eq]) (Ne.symm wy')
      (fun e => yzv ⟨yz,e.symm⟩)))
  rw [card_product] at z
  change Y.card*Z.card ≤ _ + (Y.card*Z.card)/4 at z
  have z1 := Nat.mul_le_mul_left Y.card wide.le
  have z2 := Nat.mul_le_mul_right Z.card large.le
  have dy : d ≤ Y.card := by
    linarith only [large,Nat.zero_le (h*d),dp]
  have dz : 100*(h+1)*d ≤ Z.card :=
    (Nat.mul_le_mul_left _ db).trans wide.le
  have z3 := Nat.mul_le_mul dy dz
  linarith only [z,z1,z2,z3,Nat.div_mul_le_self (Y.card*Z.card) 4,
    Nat.mul_le_mul_left (h+1) K.sq,Nat.zero_le (h*d*d),Nat.mul_pos dp dp]

end Rainbow.Ranks
