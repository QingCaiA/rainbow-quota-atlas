import Rainbow.Scales

open Finset
namespace Rainbow.Long
open Nested
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T X Y Z : Finset V} {B D F : Finset C} {c : V → V → C}
  {v w y z x : V} {b A d q a t r i j m n L R H : ℕ}
  {ρ : V → ℕ} {f : V → Finset C}

set_option maxHeartbeats 1100000 in
theorem depthConflict (hr : 1 ≤ r) (ap : 0 < a) (ad : A ≤ a*d) (db : d ≤ b)
    (B : ℕ → Finset C) (u t : ℕ → ℕ)
    (cap : ∀ j < r, Caps c S (B j) b A)
    (small : ∀ j < r, ∀ l ∈ B j, mass c S {l} ≤ 2*u j)
    (at' : ∀ j < r, a ≤ t j) (up : ∀ j < r, a ≤ u j)
    (product : ∀ j < r, A ≤ t j * u j)
    (spacing : ∀ i j, i < j → j < r → u i ≤ t j)
    (P : V → Prop) (ι : V → ℕ) (U : V → Finset V) (F : V → Finset C)
    (us : ∀ v, (U v).card ≤ allowance H) (fs : ∀ v, (F v).card ≤ allowance H)
    (hold : ∀ v w, P v → P w → ι v = ι w →
        v ∉ U w → w ∉ U v → ∀ l, Port (allowance H) c S v w l → l ∈ F v ∩ F w)
    (each : ∀ j < r, ∃ h, 0 < h ∧ h < r ∧ ∃ X ⊆ high c S (B j) (4*cutoff (allowance H)*b),
      demand (allowance H)*t j ≤ X.card ∧ ∀ v ∈ X, P v ∧ ι v = h) : False := by
  classical
  let W := fun j => high c S (B j) (4*cutoff (allowance H)*b)
  have sub (j) : W j ⊆ S := filter_subset _ _
  have wide (j) (w) (hw : w ∈ W j) :
      width (allowance H)*b < (nbr c S (B j) w).card :=
    (Nat.mul_le_mul_right b ((strongWidth _).trans (margin _))).trans_lt (mem_filter.mp hw).2
  choose h Xprop using each
  have diff (i j) (ij : i < j) (hj : j < r) :
      h i (ij.trans hj) ≠ h j hj := by
    intro eq
    have hi := ij.trans hj
    obtain ⟨_,_,X,sx,cx,ix⟩ := Xprop i hi
    obtain ⟨_,_,Z,sz,cz,iz⟩ := Xprop j hj
    exact matched (cap j hj) (cap i hi) (small i hi) (ap.trans_le (up i hi)) (ap.trans_le (at' i hi))
      (product i hi) (ad.trans (Nat.mul_le_mul (up i hi) db)) (sx.trans (sub i)) (sz.trans (sub j))
      us fs (fun v hv w hw => hold v w (ix _ hv).1 (iz _ hw).1
        ((ix _ hv).2.trans (eq.trans (iz _ hw).2.symm))) (fun w hw => wide j w (sz hw))
      (fun v hv => (Nat.mul_le_mul_right b (margin _)).trans_lt (mem_filter.mp (sx hv)).2)
      cx ((Nat.mul_le_mul_left _ (spacing _ _ ij hj)).trans cz)
  let H := fun j => if hj : j < r then h j hj else 0
  have inj : Set.InjOn H ↑(range r) := by
    intro i hi j hj e
    have a := mem_range.mp hi
    have b := mem_range.mp hj
    simp only [H,dif_pos a,dif_pos b] at e
    exact le_antisymm (le_of_not_gt (fun l => diff j i l a e.symm))
      (le_of_not_gt (fun l => diff i j l b e))
  have subH (j) (hj : j ∈ range r) : H j ∈ (range r).erase 0 := by
    have l := mem_range.mp hj
    simp only [H,dif_pos l]
    exact mem_erase.mpr ⟨(Xprop j l).1.ne',mem_range.mpr (Xprop j l).2.1⟩
  have sz := card_le_card_of_injOn H subH inj
  rw [card_erase_of_mem (mem_range.mpr (by omega : 0 < r)),card_range] at sz
  omega

lemma depthRows (pl : 1 ≤ L) (pr : 1 ≤ R) (hj : j < r)
    (cap : Caps c S B (amount L R r (j+1)) ((peak L R r))) (sn : S.card ≤ (scale L R (4*r+4)))
    (gate : Gate c S ρ f) (rk : ∀ v ∈ S, ρ v < allowance H) (fs : ∀ v, (f v).card ≤ allowance H)
    (mu : 2*(coefficient H*(scale L R (4*r+2))*amount L R r (j+1)) ≤ mass c S B) :
    need H*amount L R r j ≤
      (high c S B (4*cutoff (allowance H)*(scale L R (4*r+2)))).card := by
  have pp := fun (u v : ℕ) (e : u ≤ v) => scaleMono (L:=L) pr e
  have bd := (amountLe (L:=L) pr r (show j+1 ≤ r by omega)).trans_eq (amountLast L R r)
  apply crowd cap gate rk fs bd (t:=(scale L R (4*r+2))) (by unfold scale;positivity)
  · apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ sn)).trans
    apply threeFour pl pr;omega
  · apply pairThree pl pr;omega
  · refine ⟨(scale L R (3*r+3+j)),?_,?_,?_⟩
    · unfold amount;apply pp;omega
    · rw [pow_two];apply pairMono pr;omega
    apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left sn 2)).trans
    apply cubeFour pl pr;omega
  · have := cutpos (allowance H);omega
  have eq : amount L R r j * (scale L R (4*r+4)) = (scale L R (4*r+2)) * amount L R r (j+1) := by
    apply pairEqual;omega
  have w := Nat.mul_le_mul_left (need H*amount L R r j) sn
  rw [mul_assoc, mul_assoc, eq] at w
  apply lt_of_lt_of_le _ mu
  have le : cost (allowance H) (4*cutoff (allowance H)) + 2*need H < 2*coefficient H := by
    unfold coefficient;omega
  linarith only [w,Nat.mul_lt_mul_of_pos_right le
    (Nat.mul_pos (by unfold scale;positivity : 0 < (scale L R (4*r+2))) (amountPos pl pr r (j+1)))]

lemma truncate {P : Finset C} (g : Run c S n v w T P) (le : m ≤ n) :
    ∃ y Y Q, Run c S m v y Y Q ∧ Y ⊆ T ∧ Q ⊆ P := by
  induction g generalizing m with
  | nil hv =>
    rw [show m=0 by omega];exact ⟨_,_,_,.nil hv,Subset.rfl,Subset.rfl⟩
  | @step n u v x w T P hu b g a d dis ih =>
    cases m with
    | zero => exact ⟨_,_,_,.nil hu,singleton_subset_iff.mpr (mem_insert_self ..),empty_subset _⟩
    | succ m =>
      obtain ⟨y,Y,Q,q,s,t⟩ := ih (by omega : m ≤ n)
      exact ⟨_,_,_,.step hu b q (fun e => a (s e)) (fun e => d (s e)) (dis.mono_right t),
        insert_subset_insert _ (insert_subset_insert _ s),union_subset_union Subset.rfl t⟩

lemma limitedProfile (pr : 1 ≤ r) (rh : r ≤ H) (room : L ≤ budget H r)
    (no : ∀ v, ¬ Supply c S v r L) : ∃ p : Profile H c S, ∀ v, p.ht v < r := by
  have each (v : V) : ∃ i U F, i < r ∧ (v ∈ S → ∀ j ≤ i, FreeAt H c S v j) ∧
      ((U : Finset V).card ≤ budget H (i+1) ∧ (F : Finset C).card ≤ budget H (i+1) ∧ v ∉ U) ∧
      ∀ n w, i+1 ≤ n → ¬ Clear c S n v w U F := by
    rcases firstFailure (FreeAt H c S v) r with all|⟨i,le,haveAll,bad⟩
    · exfalso
      apply no v
      intro U F u f out
      obtain ⟨n,w,le,T,P,g,a,b⟩ := all r le_rfl pr U F (u.trans room) (f.trans room)
        out (by simp) (by simp)
      obtain ⟨z,Y,Q,q,s,t⟩ := truncate g le
      exact ⟨z,Y,Q,q,a.mono_left s,b.mono_left t⟩
    unfold FreeAt ReadyAt at bad
    push_neg at bad
    obtain ⟨U,F,u,f,v0,_,_,stop⟩ := bad
    refine ⟨i,U,F,le,?_,⟨u,f,v0⟩,stop⟩
    intro vs j hj
    by_cases e : j=0
    · subst j
      intro X G _ _ z _ _
      exact ⟨0,v,le_rfl,_,_,.nil vs,by simp [z],by simp⟩
    exact haveAll j hj (by omega)
  choose h U F good using each
  exact ⟨⟨h,U,F,fun v => ((good v).1.le.trans rh),fun v => (good v).2.1,
    fun v => (good v).2.2.1,fun v => (good v).2.2.2⟩,fun v => (good v).1⟩

set_option maxHeartbeats 1000000 in
theorem deny (hr : 1 ≤ r) (rh : r ≤ H) (p : Profile H c S)
    (sc : ∀ u v, c u v = c v u) (low : ∀ v, p.ht v < r)
    (ad : A ≤ a*d) (ap : 0 < a) (db : d ≤ b)
    (B : ℕ → Finset C) (u t : ℕ → ℕ)
    (cap : ∀ j < r, Caps c S (B j) b A)
    (small : ∀ j < r, ∀ l ∈ B j, mass c S {l} ≤ 2*u j)
    (at' : ∀ j < r, a ≤ t j) (up : ∀ j < r, a ≤ u j)
    (product : ∀ j < r, A ≤ t j * u j)
    (spacing : ∀ i j, i < j → j < r → u i ≤ t j)
    (many : ∀ j < r, need H*t j ≤ (high c S (B j) (4*cutoff (allowance H)*b)).card) : False := by
  classical
  let W := fun j => high c S (B j) (4*cutoff (allowance H)*b)
  have sub (j) : W j ⊆ S := filter_subset _ _
  have wide (j) (w) (hw : w ∈ W j) :
      width (allowance H)*b < (nbr c S (B j) w).card :=
    (Nat.mul_le_mul_right b ((strongWidth _).trans (margin _))).trans_lt (mem_filter.mp hw).2
  have us (v) : (p.U v).card ≤ allowance H :=
    (p.price v).1.trans (by unfold budget allowance;omega)
  have fs (v) : (p.F v).card ≤ allowance H :=
    (p.price v).2.1.trans (by unfold budget allowance;omega)
  refine depthConflict hr ap ad db B u t cap small at' up product spacing (· ∈ S) p.ht p.U p.F us fs ?_ ?_
  · intro v w a b eq vw wv l k
    exact mem_inter.mpr ⟨p.hit b eq.le wv k,p.hit a eq.ge vw (k.reverse sc)⟩
  intro j hj
  have good (v) (hv : v ∈ W j) : 0 < p.ht v ∧ p.ht v < r := by
    refine ⟨p.positive (firm (cap j hj) (sub _ hv) ?_),?_⟩
    · have h := wide j v hv
      unfold width at h
      linarith only [h,Nat.zero_le ((allowance H+1)*b)]
    exact low v
  have tp := ap.trans_le (at' j hj)
  have big : r*(demand (allowance H)*t j) < (W j).card := by
    apply lt_of_lt_of_le _ (many j hj)
    unfold need
    linarith only [tp,Nat.zero_le (allowance H*t j),Nat.mul_le_mul_right (demand (allowance H)*t j) rh]
  obtain ⟨i,h,l,Z,tz,card,s⟩ := selectIndex p.ht good big
  exact ⟨i,h,l,Z,tz,card.le,fun v hv => ⟨sub j (tz hv),s v hv⟩⟩


set_option maxHeartbeats 1100000 in
theorem oneRoot (hr : 1 ≤ r) (rh : r ≤ H) (room : n ≤ budget H r)
    (pl : 1 ≤ L) (pr : 1 ≤ R) (sn : S.card ≤ scale L R (4*r+4))
    (sc : ∀ u v, c u v = c v u) (all : ∀ l, mass c S {l} ≤ 2*peak L R r)
    (B : ℕ → Finset C)
    (small : ∀ j ≤ r, 1 ≤ j → ∀ l ∈ B j, mass c S {l} ≤ 2*amount L R r j)
    (mu : ∀ j ≤ r, 1 ≤ j → 2*(coefficient H*scale L R (4*r+2)*amount L R r j) ≤ mass c S (B j)) :
    ∃ v, Supply c S v r n := by
  by_contra! no
  obtain ⟨p,low⟩ := limitedProfile hr rh room no
  obtain ⟨f,fs,gate⟩ := p.gate
  have rk (v) (_ : v ∈ S) : p.ht v < allowance H := by
    have := p.bound v;unfold allowance;omega
  have cap (j) (h : 1 ≤ j) (l : j ≤ r) : Caps c S (B j) (amount L R r j) ((peak L R r)) :=
    ⟨sc,amountPos pl pr r j,by rw [pow_two];apply oneTwo pl pr;omega,
      all,small j l h⟩
  have topCap (j) (h : j ≤ r) : amount L R r j ≤ (scale L R (4*r+2)) :=
    (amountLe (L:=L) pr r h).trans_eq (amountLast L R r)
  refine deny hr rh p sc low (a:=amount L R r 0) (d:=amount L R r 1) ?_ (amountPos pl pr _ _)
    (topCap 1 (by omega)) (fun j => B (j+1)) (fun j => amount L R r (j+1)) (amount L R r)
    (fun j hj => raiseCap (cap _ (by omega) hj) (topCap _ hj))
    (fun j hj => small _ hj (by omega)) (fun _ _ => amountLe (L:=L) pr _ (Nat.zero_le _))
    (fun _ _ => amountLe (L:=L) pr _ (Nat.zero_le _)) ?_ ?_ ?_
  · apply oneTwo pl pr;omega
  · intro j _
    apply oneTwo pl pr;omega
  · exact fun _ _ ij _ => amountLe (L:=L) pr _ ij
  exact fun j hj => depthRows (H:=H) pl pr hj (cap _ (by omega) hj) sn gate rk fs (mu _ hj (by omega))

end Rainbow.Long
