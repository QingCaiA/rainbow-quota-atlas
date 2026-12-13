import Rainbow.Path111

/-! Rooting at the first internal joint before the short end. The
coordinate lemmas adapt Ports100 to ONE chain per terminal. -/
open Finset Filter
namespace Rainbow.ArmClosure
open Spectrum Profile Ranks ChainRate
open Substitution (EndPoint Exact power HasPower)
variable {q r t i j s : ℕ}

noncomputable def port (q r t i z : ℕ) :=
  if z ≤ 2*r then (path q r t).atArm (2*i) (2*r-z)
  else (path q r t).atArm (2*i+1) (z-2*r)

lemma leftArm (z) (hz : z ≤ 2*r) :
    port q r t i z = (path q r t).atArm (2*i) (2*r-z) := if_pos hz

lemma atRoot (q r t i) : port q r t i (2*r) = base i := by
  rw [leftArm _ le_rfl,Nat.sub_self,atArm,if_pos rfl]
  exact congrArg base (show 2*i/2=i by omega)

lemma rightArm (z) (hz : 2*r ≤ z) :
    port q r t i z = (path q r t).atArm (2*i+1) (z-2*r) := by
  rcases hz.eq_or_lt with rfl|l
  · rw [atRoot,Nat.sub_self,atArm,if_pos rfl]
    exact congrArg base (show i=(2*i+1)/2 by omega)
  exact if_neg (by omega)

lemma portCoord (q r t i z) :
    port q r t i z =
      if z < 2*r then (2*i,2*r-z) else if z = 2*r then base i else (2*i+1,z-2*r) := by
  rcases lt_trichotomy z (2*r) with a|a|a
  · rw [if_pos a,leftArm _ a.le,atArm,if_neg (by omega)]
  · subst z;rw [atRoot,if_neg (lt_irrefl _),if_pos rfl]
  rw [if_neg (by omega),if_neg (by omega),rightArm _ a.le,atArm,if_neg (by omega)]

set_option maxHeartbeats 800000 in
theorem intersections (q r t i j z w) :
    port q r t i z = port q r t j w ↔ i=j ∧ z=w := by
  rw [portCoord,portCoord]
  unfold Profile.base
  split_ifs <;> simp only [Prod.mk.injEq] <;> constructor <;> intro e <;> try omega
  all_goals simp_all

lemma lengths (hi : i < q) (e : EndPoint q i) (r t) :
    (path q r t).len (2*i) = r ∧ (path q r t).len (2*i+1)=t := by
  simpa only [if_pos e] using atSite hi r t

theorem chainIn (hi : i < q) (e : EndPoint q i) (r t) :
    port q r t i (2*r) = base i ∧
    (∀ z ≤ 2*(r+t), port q r t i z ∈ (path q r t).vertices) ∧
    Set.InjOn (port q r t i) ↑(range (2*(r+t)+1)) ∧
    ∀ z w, loose (r+t) z w → (path q r t).Edge line (port q r t i z) (port q r t i w) := by
  have a : 2*i < (path q r t).m := show 2*i < 2*q by omega
  have u : 2*i+1 < (path q r t).m := show 2*i+1 < 2*q by omega
  obtain ⟨l,d⟩ := lengths hi e r t
  refine ⟨atRoot _ _ _ _,?_,fun z _ w _ p => ((intersections _ _ _ _ _ _ _).mp p).2,?_⟩
  · intro z hz
    by_cases g : z ≤ 2*r
    · rw [leftArm _ g]
      exact arm_in a (by omega)
    rw [rightArm _ (by omega)]
    exact arm_in u (by omega)
  rintro z w ⟨ne,j,h,x,y,p,h'⟩
  by_cases g : j < r
  · rw [leftArm _ (by omega),leftArm w (by omega)]
    exact edge_arm a ⟨by omega,r-1-j,by omega,by omega,by omega,by omega,by omega⟩
  rw [rightArm _ (by omega),rightArm w (by omega)]
  exact edge_arm u ⟨by omega,j-r,by omega,by omega,by omega,by omega,by omega⟩

theorem armBack (hi : i < q) (e : EndPoint q i) (r t) (a z w)
    (which : a=2*i ∨ a=2*i+1) (edge : loose ((path q r t).len a) z w) :
    ∃ x y, loose (r+t) x y ∧ (path q r t).atArm a z = port q r t i x ∧
      (path q r t).atArm a w = port q r t i y := by
  obtain ⟨l,d⟩ := lengths hi e r t
  obtain ⟨ne,j,h,x,y,p,h'⟩ := edge
  rcases which with rfl|rfl
  · refine ⟨2*r-z,2*r-w,⟨by omega,r-1-j,by omega,by omega,by omega,by omega,by omega⟩,?_,?_⟩
    · rw [leftArm _ (by omega),show 2*r-(2*r-z)=z by omega]
    rw [leftArm _ (by omega),show 2*r-(2*r-w)=w by omega]
  refine ⟨2*r+z,2*r+w,⟨by omega,r+j,by omega,by omega,by omega,by omega,by omega⟩,?_,?_⟩
  · rw [rightArm _ (by omega),Nat.add_sub_cancel_left]
  rw [rightArm _ (by omega),Nat.add_sub_cancel_left]

theorem chainRate (hs : 2 ≤ s) :
    Exact (range (2*(2*s+1)+1)) (loose (2*s+1)) (2*s+1) := by
  apply Substitution.exactOf (C:=16*(s:ℝ)+11) (by positivity)
  · exact fun _ hk => ⟨_,exact_g (by omega) hk⟩
  simpa only [Law,power,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using
    (paired_order hs).2

lemma double (hd : 2 ≤ s) :
    power (2*(2*s)+1) = 2/(3-power (2*s+1)) ∧
    power (2*(2*s)+2) = (1+power (2*s+1))/2 := by
  have pos : 0 < (s:ℝ) := by positivity
  unfold power
  push_cast
  constructor
  · have a : 0 < 3 - (1+1/(2*(s:ℝ)+1)) := by
      have l := one_div_lt_one_div_of_lt (show (0:ℝ)<1 by norm_num)
        (show 1 < 2*(s:ℝ)+1 by linarith)
      linarith
    apply (eq_div_iff a.ne').mpr
    field_simp
    ring
  field_simp
  ring

theorem operation (hs : 2 ≤ s) (hq : 3 ≤ q) :
    HasPower (range (2*(2*s+1)+1)) (loose (2*s+1)) (power (2*s+1)) ∧
    HasPower (path 2 (2*s) 1).vertices ((path 2 (2*s) 1).Edge line) (2/(3-power (2*s+1))) ∧
    HasPower (path q (2*s) 1).vertices ((path q (2*s) 1).Edge line) ((1+power (2*s+1))/2) ∧
    Tendsto (fun k => (value q (2*s) 1 k:ℝ)/value 2 (2*s) 1 k) atTop (nhds 0) := by
  rw [← (double hs).1,← (double hs).2]
  obtain ⟨_,_,u,v,ratio⟩ := contrast hq (by omega : 2 ≤ 2*s) (by omega : 1 ≤ 1) (by omega)
  exact ⟨chainRate hs,u,v,ratio⟩

end Rainbow.ArmClosure
