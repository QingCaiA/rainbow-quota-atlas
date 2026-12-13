import Rainbow.Count92

open Finset Filter
namespace Rainbow.Ranks
open Long (Run Supply Clear Gate)
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T X Y Z : Finset V} {B D F P Q : Finset C} {c : V → V → C}
  {v w z : V} {b A h a t r i j s d L k n m x M : ℕ}

lemma reduceBudget (p : Long.Supply c S v n h) (l : a ≤ h) : Long.Supply c S v n a :=
  fun U F u f => p U F (u.trans l) (f.trans l)

lemma extra (hr : 2 ≤ r) (px : 1 ≤ x) (hp : 1 ≤ h) (st : Stock c S r x (labels r h))
    (o : Board c S (r+1) L a) (ah : a ≤ h) (ts : T ⊆ S)
    (small : 2*price h (r+1)*T.card ≤ labels r h*bulk r x) :
    ∃ D z Y, Caps c S D (quota r x 1) (ceiling r x) ∧
      (∀ i ∈ D, mass c S {i} ≤ 2*quota r x 0) ∧
      Fans c S D z Y (quota r x 1) h ∧ ∀ y ∈ Y, y ∉ T := by
  obtain ⟨sc,sn,mx,all⟩ := st
  obtain ⟨D,cap,low,_⟩ := all 0 (Nat.zero_le _)
  have pp (i j : ℕ) (ij : i ≤ j) : x^i ≤ x^j := Nat.pow_le_pow_right px ij
  have thin (i) (hi : i ∈ D) : mass c S {i} ≤ 2*quota r x (0+1) :=
    (cap i hi).trans (Nat.mul_le_mul_left _ (pp _ _ (by omega)))
  have K := counted sc mx thin px
  obtain ⟨f,sz,gt⟩ := o.lists
  have eq : x^(4*r)*quota r x 1 = bulk r x*quota r x 0 := by
    unfold quota bulk;rw [← pow_add,← pow_add];congr 1;omega
  have room : 2*price h (r+1) < labels r h := by unfold labels;omega
  have pos : 0 < bulk r x*quota r x 0 := by unfold bulk quota;positivity
  obtain ⟨z,Y,g,s⟩ := anchor (d:=x^(4*r)) (t:=x^(2*r+2)) (h:=h) K gt (fun v _ => o.lt v)
    (fun v => (sz v).trans (by omega)) hp cap
    (by unfold quota;apply pp;omega) (by positivity)
    (by apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ sn))
        unfold size ceiling quota;simp only [← pow_add,← pow_mul];apply pp;omega)
    (by unfold ceiling quota;simp only [← pow_add];apply pp;omega)
    (by refine ⟨x^(3*r+2),?_,?_,?_⟩
        · unfold quota;apply pp;omega
        · unfold quota;rw [← pow_mul,← pow_add];apply pp;omega
        apply le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left sn 2))
        unfold size quota;simp only [← pow_mul,← pow_add];apply pp;omega) ts
    (by rw [show 0+1=1 by rfl,eq]
        linarith only [low,Nat.mul_le_mul_right (quota r x 0) small,
          Nat.mul_lt_mul_of_pos_right room pos])
  exact ⟨D,z,Y,K,cap,g,s⟩

def Nearby (o : Board c S (r+1) L a) (h : ℕ) (z w : V) :=
  w ∉ o.U z ∧ ∃ i, Port c S h z w i

lemma plentiful (hr : 2 ≤ r) (px : 1 ≤ x) (hp : 1 ≤ h) (_hi : i < r)
    (o : Board c S (r+1) L a) (ah : a ≤ h)
    (H : Caps c S B (bulk r x) (ceiling r x))
    (K : Caps c S D (quota r x 1) (ceiling r x))
    (tiny : ∀ j ∈ D, mass c S {j} ≤ 2*quota r x 0)
    (g : Fans c S D z Y (quota r x 1) h)
    (lo : ∀ y ∈ Y, (nbr c S B y).card ≤ cutoff r h*bulk r x)
    (count : many r h*quota r x i ≤ (rows c S B r x h).card) :
    ∃ j, ∃ X ⊆ rows c S B r x h, 2*(width h*quota r x i) ≤ X.card ∧
        ∀ v ∈ X, Nearby o h z v ∧ o.rank v = j := by
  classical
  let T := rows c S B r x h
  let E := insert z (o.U z)
  let A := T.filter (Nearby o h z)
  let N := (T \ A) \ E
  have sub : N ⊆ T := sdiff_subset.trans sdiff_subset
  have e : E.card ≤ h+1 := (card_insert_le ..).trans (by have := (o.sz z).1;omega)
  have bound : N.card ≤ 3*quota r x 0 := by
    apply near H K g tiny (by unfold ceiling quota;rw [← pow_add];apply Nat.pow_le_pow_right px;omega)
      (sub.trans (filter_subset _ _)) (fun v hv => rowsWide _ (sub hv)) _
      (qle px (by omega : 0 < r)) hp
    · intro w hw
      obtain ⟨k,out⟩ := mem_sdiff.mp hw
      simp only [E,mem_insert,not_or] at out
      exact ⟨Ne.symm out.1,fun p => (mem_sdiff.mp k).2 (mem_filter.mpr ⟨sub hw,out.2,p⟩)⟩
    intro w hw y hy
    have big := (mem_filter.mp (sub hw)).2
    linarith only [big,lo y hy]
  have sub' : T ⊆ A ∪ E ∪ N := by
    intro v hv
    simp only [N,mem_union,mem_sdiff,hv];tauto
  have q0 : 1 ≤ quota r x i := show 0 < quota r x i by unfold quota;positivity
  have smaller : quota r x 0 ≤ quota r x i := Nat.pow_le_pow_right px (by omega)
  have high : (r+1)*(2*(width h*quota r x i)) < A.card := by
    change many r h*quota r x i ≤ T.card at count
    unfold many at count
    linarith only [card_le_card sub',card_union_le (A ∪ E) N,card_union_le A E,e,bound,
      Nat.mul_le_mul_left h q0,q0,smaller,count]
  let pick := fun j => A.filter fun v => o.rank v = j
  have cover : A ⊆ (range (r+1)).biUnion pick := fun v hv =>
    mem_biUnion.mpr ⟨_,mem_range.mpr (o.lt v),mem_filter.mpr ⟨hv,rfl⟩⟩
  obtain ⟨j,big⟩ : ∃ j, 2*(width h*quota r x i) ≤ (pick j).card := by
    apply Classical.byContradiction
    intro no
    push_neg at no
    have u := (card_le_card cover).trans (card_biUnion_le_card_mul _ _ _ (fun j _ => (no j).le))
    rw [card_range] at u;omega
  exact ⟨j,pick j,(filter_subset _ _).trans (filter_subset _ _),big,fun v hv =>
    ⟨(mem_filter.mp (mem_filter.mp hv).1).2,(mem_filter.mp hv).2⟩⟩

lemma arrange {f : ℕ → ℕ} {X : ℕ → Finset V} (sc : ∀ u v, c u v = c v u)
    (o : Board c S (r+1) L a) (ah : a ≤ h) (pos : 1 ≤ o.rank z)
    (alive : ∀ i < r, (X i).Nonempty)
    (ok : ∀ i < r, ∀ v ∈ X i, Nearby o h z v ∧ o.rank v = f i)
    (positive : ∀ i < r, 1 ≤ f i)
    (meet : ∀ i < r, ∀ j < r, i < j → Linked c S h (X i) (X j)) :
    Nonempty (Ladder c S r h o) := by
  have diff (i) (hi : i < r) (j) (hj : j < r) (e : i < j) : f i ≠ f j :=
    (meet i hi j hj e).diff sc o ah (fun v hv => (ok _ hi _ hv).2) (fun v hv => (ok _ hj _ hv).2)
  have inj : Set.InjOn f ↑(range r) := by
    intro i a j b eq
    have hi := mem_range.mp a
    have hj := mem_range.mp b
    rcases lt_trichotomy i j with l|l|l
    · exact (diff i hi j hj l eq).elim
    · exact l
    exact (diff j hj i hi l eq.symm).elim
  have eq : (range r).image f = (range (r+1)).erase 0 := by
    apply eq_of_subset_of_card_le
    · intro u hu
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
      have p := mem_range.mp hi
      obtain ⟨v,hv⟩ := alive i p
      exact mem_erase.mpr ⟨Nat.ne_of_gt (positive _ p),mem_range.mpr
        (((ok i p v hv).2.symm).trans_lt (o.lt _))⟩
    rw [card_image_of_injOn inj,card_erase_of_mem (by simp),card_range,card_range];omega
  have inv (j : ℕ) (p : 1 ≤ j) (l : j ≤ r) : ∃ i < r, f i=j := by
    have e : j ∈ (range r).image f := by
      rw [eq];exact mem_erase.mpr ⟨by omega,mem_range.mpr (by omega)⟩
    obtain ⟨i,h,g⟩ := mem_image.mp e
    exact ⟨i,mem_range.mp h,g⟩
  choose! b small right using inv
  refine ⟨⟨z,pos,fun j => X (b j),fun i p l => alive _ (small i p l),?_,?_,?_⟩⟩
  · exact fun i p l v hv => (ok _ (small i p l) _ hv).2.trans (right i p l)
  · exact fun i p l v hv => (ok _ (small i p l) _ hv).1
  intro i p l
  have q := small i p l.le
  have u := small (i+1) (by omega) l
  rcases lt_trichotomy (b i) (b (i+1)) with e|e|e
  · exact meet _ q _ u e
  · have := congrArg f e
    rw [right i p l.le,right (i+1) (by omega) l] at this;omega
  exact (meet _ u _ q e).symm sc

set_option maxHeartbeats 1200000 in
theorem stages (hr : 2 ≤ r) (px : 1 ≤ x) (hp : 1 ≤ h) (st : Stock c S r x (labels r h))
    (o : Board c S (r+1) L a) (ah : a ≤ h) :
    Nonempty (Ladder c S r h o) := by
  classical
  have all (i) (hi : i < r) := st.2.2.2 (i+1) hi
  choose! B cap low high using all
  obtain ⟨T,ts,small,lo⟩ := thinUnion (h:=h) px high
  obtain ⟨D,z,Y,K,tiny,g,avoid⟩ := extra hr px hp st o ah ts small
  have H (i) (hi : i < r) := counted st.1 st.2.2.1 (cap i hi) px
  have J (i) (hi : i < r) := inflated (H i hi) (qle px hi)
  have step (i) (hi : i < r) := plentiful hr px hp hi o ah (J i hi) K tiny g
    (fun y hy => lo i hi y (mem_nbr.mp (g.2.1 hy)).1 (avoid _ hy))
    (crowd hr px hp hi st.2.1 (H i hi) (low i hi) o ah)
  choose! f X sub count tag using step
  have alive (i) (hi : i < r) : (X i).Nonempty := by
    have := width_pos h
    exact card_pos.mp (lt_of_lt_of_le (by unfold quota;positivity) (count i hi))
  have grp (i) (hi : i < r) : Group c S r x h i (X i) :=
    ⟨(sub i hi).trans (filter_subset _ _),count i hi,B i,J i hi,cap i hi,
      fun v hv => rowsWide _ (sub i hi hv)⟩
  apply arrange st.1 o ah (o.first z (reduceBudget (g.firm K) ah)) alive tag _
    (fun i hi j hj e => (grp i hi).link px hr hp (grp j hj) e)
  intro i hi
  obtain ⟨v,hv⟩ := alive i hi
  rw [← (tag i hi v hv).2]
  exact o.first v (reduceBudget (firm (J i hi) (grp i hi |>.1 hv)
    (rowsWide v (sub i hi hv))) ah)

end Rainbow.Ranks
