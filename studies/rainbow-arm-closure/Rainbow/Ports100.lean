import Rainbow.Frame100
import Rainbow.Geometry96

/-! Two copies of one rooted chain at each end. The intermediate
vertices need only two triangles each, however long the end chains. -/
open Finset Filter
namespace Rainbow.Substitution
open Spectrum Profile Ranks ChainRate
variable {q r t a i b j m n : ℕ}

def EndPoint (q i : ℕ) := i=0 ∨ i+1=q

noncomputable instance (q i) : Decidable (EndPoint q i) := by unfold EndPoint; infer_instance

noncomputable def bundle (q r t : ℕ) : Profile :=
  ⟨q,4*q,fun a => a/4,
    fun a => if a%4 < 2 then (if EndPoint q (a/4) then r else 1)
      else (if EndPoint q (a/4) then t else 0),
    by intro a h;change a/4 < q;omega⟩

lemma twins (hi : i < q) : (bundle q r t).Twin (if EndPoint q i then r else 1) i := by
  refine ⟨4*i,show 4*i < 4*q by omega,4*i+1,show 4*i+1 < 4*q by omega,by omega,
    show 4*i/4=i by omega,show (4*i+1)/4=i by omega,?_,?_⟩ <;>
    simp only [bundle,show 4*i/4=i by omega,show (4*i+1)/4=i by omega,
      if_pos (show 4*i%4<2 by omega),if_pos (show (4*i+1)%4<2 by omega),le_refl]

lemma full (q t) (hr : 1 ≤ r) : (bundle q r t).Full 1 := by
  intro i hi
  obtain ⟨a,ha,b,hb,ne,p,d,u,v⟩ := twins (r:=r) (t:=t) (q:=q) (i:=i) hi
  have bound : 1 ≤ if EndPoint q i then r else 1 := by split <;> omega
  exact ⟨a,ha,b,hb,ne,p,d,bound.trans u,bound.trans v⟩

theorem pathFrame (hq : 1 ≤ q) (hr : 1 ≤ r) (ht : t ≤ r) :
    Frame (bundle q r t) line (range q) (range q) r := by
  have atEnd (i) (hi : i < q) (e : EndPoint q i) : (bundle q r t).Twin r i := by
    simpa only [if_pos e] using twins (r:=r) (t:=t) hi
  refine ⟨Subset.rfl,⟨0,mem_range.mpr hq,atEnd _ hq (.inl rfl)⟩,
    fun _ a _ b _ => iff_of_true a b,?_,?_⟩
  · intro a _ m
    rw [height,if_pos m]
    simp only [bundle];split_ifs <;> omega
  intro i hi
  have u := mem_range.mp hi
  refine ⟨full q t hr i u,?_⟩
  by_cases e : EndPoint q i
  · exact .inl (atEnd _ u e)
  unfold EndPoint at e
  exact .inr ⟨i-1,mem_range.mpr (by omega),i+1,mem_range.mpr (by omega),by omega,.inr (by omega),.inl rfl⟩

theorem pathLaw (hq : 1 ≤ q) (hr : 2 ≤ r) (ht : t ≤ r) :
    Graph.Connected ((bundle q r t).Edge line) (bundle q r t).vertices ∧
    Two (bundle q r t).vertices ((bundle q r t).Edge line) ∧
    Exact (bundle q r t).vertices ((bundle q r t).Edge line)
      (if q ≤ 2 then 2*r+1 else 2*r+2) := by
  have rule := classify hr line_sym line_loop (line_tree q) (pathFrame hq (by omega : 1 ≤ r) ht)
  refine ⟨Profile.connected hq,Profile.two hq le_rfl (full q t (by omega)),?_⟩
  split
  next le =>
    have f : range q ⊆ range 2 := range_mono le
    exact rule.1 fun a ha b hb g v hv w hw => line_few a (f ha) b (f hb) g v (f hv) w (f hw)
  next gt =>
    have f : range 3 ⊆ range q := range_mono (by omega)
    exact rule.2 fun u => line_many fun a ha b hb g v hv w hw => u a (f ha) b (f hb) g v (f hv) w (f hw)

/-- Slot b (0 or 1) joins the left arm backwards to the right arm.
The image of joint 2r is the base vertex itself. -/
noncomputable def port (q r t i b z : ℕ) :=
  if z ≤ 2*r then (bundle q r t).atArm (4*i+b) (2*r-z)
  else (bundle q r t).atArm (4*i+b+2) (z-2*r)

lemma leftArm (hb : b < 2) (z) (hz : z ≤ 2*r) :
    port q r t i b z = (bundle q r t).atArm (4*i+b) (2*r-z) ∧
    (bundle q r t).parent (4*i+b) = i :=
  ⟨if_pos hz,show (4*i+b)/4=i by omega⟩

lemma atRoot (q r t i) (hb : b < 2) : port q r t i b (2*r) = base i := by
  obtain ⟨p,e⟩ := leftArm (q:=q) (t:=t) (i:=i) hb _ (le_refl (2*r))
  rw [p,Nat.sub_self,atArm,if_pos rfl,e]

lemma rightArm (hb : b < 2) (z) (hz : 2*r ≤ z) :
    port q r t i b z = (bundle q r t).atArm (4*i+b+2) (z-2*r) := by
  rcases hz.eq_or_lt with rfl|l
  · rw [atRoot _ _ _ _ hb,Nat.sub_self,atArm,if_pos rfl]
    exact congrArg base (show i=(4*i+b+2)/4 by omega)
  exact if_neg (by omega)

lemma portCoord (q r t i) (hb : b < 2) (z) :
    port q r t i b z =
      if z < 2*r then (4*i+b,2*r-z)
      else if z = 2*r then base i else (4*i+b+2,z-2*r) := by
  rcases lt_trichotomy z (2*r) with a|a|a
  · rw [if_pos a,(leftArm hb _ a.le).1,atArm,if_neg (by omega)]
  · subst z;rw [atRoot _ _ _ _ hb,if_neg (lt_irrefl _),if_pos rfl]
  rw [if_neg (by omega),if_neg (by omega),rightArm hb _ a.le,atArm,if_neg (by omega)]

set_option maxHeartbeats 800000 in
theorem intersections (q r t i j) (hb : b < 2) {d : ℕ} (hd : d < 2) (z w) :
    port q r t i b z = port q r t j d w ↔
      i=j ∧ z=w ∧ (b=d ∨ z=2*r) := by
  rw [portCoord _ _ _ _ hb,portCoord _ _ _ _ hd]
  unfold Profile.base
  split_ifs <;> simp only [Prod.mk.injEq] <;> constructor <;> intro e <;> try omega
  all_goals simp_all

lemma lengths (e : EndPoint q i) (hb : b < 2) (r t) :
    (bundle q r t).len (4*i+b) = r ∧ (bundle q r t).len (4*i+b+2)=t := by
  simp only [bundle,if_pos (show (4*i+b)%4<2 by omega),if_neg (show ¬(4*i+b+2)%4<2 by omega),
    show (4*i+b)/4=i by omega,show (4*i+b+2)/4=i by omega,if_pos e,and_self]

theorem chainIn (hi : i < q) (e : EndPoint q i) (hb : b < 2) (r t) :
    port q r t i b (2*r) = base i ∧
    (∀ z ≤ 2*(r+t), port q r t i b z ∈ (bundle q r t).vertices) ∧
    Set.InjOn (port q r t i b) ↑(range (2*(r+t)+1)) ∧
    ∀ z w, loose (r+t) z w →
      (bundle q r t).Edge line (port q r t i b z) (port q r t i b w) := by
  have a : 4*i+b < (bundle q r t).m := show 4*i+b < 4*q by omega
  have u : 4*i+b+2 < (bundle q r t).m := show 4*i+b+2 < 4*q by omega
  obtain ⟨l,d⟩ := lengths e hb r t
  refine ⟨atRoot _ _ _ _ hb,?_,fun z _ w _ p => ((intersections _ _ _ _ _ hb hb z w).mp p).2.1,?_⟩
  · intro z hz
    by_cases g : z ≤ 2*r
    · rw [(leftArm hb _ g).1]
      exact arm_in a (by omega)
    rw [rightArm hb _ (by omega)]
    exact arm_in u (by omega)
  rintro z w ⟨ne,j,h,x,y,p,h'⟩
  by_cases g : j < r
  · rw [(leftArm hb _ (by omega)).1,(leftArm hb w (by omega)).1]
    exact edge_arm a ⟨by omega,r-1-j,by omega,by omega,by omega,by omega,by omega⟩
  rw [rightArm hb _ (by omega),rightArm hb w (by omega)]
  exact edge_arm u ⟨by omega,j-r,by omega,by omega,by omega,by omega,by omega⟩

/-- Every edge on either of the two arms comes from its chain. -/
theorem armBack (e : EndPoint q i) (hb : b < 2) (r t) (a z w)
    (which : a=4*i+b ∨ a=4*i+b+2) (edge : loose ((bundle q r t).len a) z w) :
    ∃ x y, loose (r+t) x y ∧ (bundle q r t).atArm a z = port q r t i b x ∧
      (bundle q r t).atArm a w = port q r t i b y := by
  obtain ⟨l,d⟩ := lengths e hb r t
  obtain ⟨ne,j,h,x,y,p,h'⟩ := edge
  rcases which with rfl|rfl
  · refine ⟨2*r-z,2*r-w,⟨by omega,r-1-j,by omega,by omega,by omega,by omega,by omega⟩,?_,?_⟩
    · rw [(leftArm hb _ (by omega)).1,show 2*r-(2*r-z)=z by omega]
    rw [(leftArm hb _ (by omega)).1,show 2*r-(2*r-w)=w by omega]
  refine ⟨2*r+z,2*r+w,⟨by omega,r+j,by omega,by omega,by omega,by omega,by omega⟩,?_,?_⟩
  · rw [rightArm hb _ (by omega),Nat.add_sub_cancel_left]
  rw [rightArm hb _ (by omega),Nat.add_sub_cancel_left]

end Rainbow.Substitution
