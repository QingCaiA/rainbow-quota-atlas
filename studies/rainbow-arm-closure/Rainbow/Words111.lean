import Rainbow.Handle111

/-! Append a single private arm per letter. The word, graph and all
lengths are fixed before the number of colours is chosen. -/
open Finset Filter
namespace Rainbow.ArmClosure
open Spectrum Profile Ranks
open Substitution (Exact HasPower power)
variable {P Q R : Profile} {G : ℕ → ℕ → Prop} {i j s r a b : ℕ}
    {U V : List (ℕ × ℕ)}

noncomputable def add (P : Profile) (i s : ℕ) (hi : i < P.q) : Profile :=
  ⟨P.q,P.m+1,fun a => if a < P.m then P.parent a else i,
    fun a => if a < P.m then P.len a else s,
    by intro a _;simp only;split;exact P.valid _ (by assumption);exact hi⟩

noncomputable def site (i a z : ℕ) := if z=0 then base i else (a,z)

theorem attachment (hi : i < P.q) (s) (u v : ℕ × ℕ) :
    ((add P i s hi).Edge G u v ↔ P.Edge G u v ∨
      ∃ x y, ChainRate.loose s x y ∧ u=site i P.m x ∧ v=site i P.m y) := by
  simp only [Edge,add,atArm,site]
  constructor
  · rintro (e|⟨a,ha,x,y,k,h,g⟩)
    · exact .inl (.inl e)
    by_cases l : a < P.m
    · simp only [if_pos l] at k h g
      exact .inl (.inr ⟨a,l,x,y,k,h,g⟩)
    have eq : a=P.m := by omega
    subst a
    simp only [if_neg (Nat.lt_irrefl _)] at k h g
    exact .inr ⟨x,y,k,h,g⟩
  rintro ((e|⟨a,ha,x,y,k,h,g⟩)|⟨x,y,k,h,g⟩)
  · exact .inl e
  · refine .inr ⟨a,by omega,x,y,?_⟩
    simp only [if_pos ha]
    exact ⟨k,h,g⟩
  refine .inr ⟨P.m,by omega,x,y,?_⟩
  simp only [if_neg (Nat.lt_irrefl _)]
  exact ⟨k,h,g⟩

lemma twinAdd (hi : i < P.q) (s) (h : P.Twin r j) : (add P i s hi).Twin r j := by
  obtain ⟨a,ha,b,hb,g,e,f,l,m⟩ := h
  simp only [Twin,add]
  refine ⟨a,by omega,b,by omega,g,?_⟩
  simp only [if_pos ha,if_pos hb]
  exact ⟨e,f,l,m⟩

lemma Input.addOne (h : Input P r) (hi : i < P.q) (hs : s ≤ r) : Input (add P i s hi) r := by
  refine ⟨fun j hj => twinAdd hi _ (h.full j hj),?_,?_⟩
  · intro a ha
    simp only [add]
    split
    · exact h.cap _ (by assumption)
    exact hs
  obtain ⟨a,ha,b,hb,ne,p,l,u⟩ := h.marked
  simp only [add]
  refine ⟨a,by omega,b,by omega,ne,?_⟩
  simp only [if_pos ha,if_pos hb]
  exact ⟨p,l,u⟩

lemma farAdd (hi : i < P.q) (hs : s ≤ r) :
    Far (add P i s hi) r ↔ Far P r ∨ (2 ≤ i ∧ s=r) := by
  simp only [Far,add]
  constructor
  · rintro ⟨a,h,p,l⟩
    by_cases e : a < P.m
    · left
      rw [if_pos e] at p l
      exact ⟨_,e,p,l⟩
    rw [if_neg e] at p l
    exact .inr ⟨p,le_antisymm hs l⟩
  rintro (⟨a,h,p,l⟩|⟨u,e⟩)
  · exact ⟨a,by omega,by rw [if_pos h];exact p,by rw [if_pos h];exact l⟩
  exact ⟨P.m,by omega,by simp [u],by simp [e]⟩

inductive Apply (r : ℕ) : Profile → List (ℕ × ℕ) → Profile → Prop
  | nil (P) : Apply r P [] P
  | cons {P Q i s V} (hi : i < P.q) : s ≤ r → Apply r (add P i s hi) V Q →
      Apply r P ((i,s)::V) Q

def Hit (r : ℕ) (U : List (ℕ × ℕ)) := ∃ i, (i,r) ∈ U ∧ 2 ≤ i

theorem Apply.append (u : Apply r P U Q) (v : Apply r Q V R) : Apply r P (U++V) R := by
  induction u with
  | nil => exact v
  | cons hi hs _ ih => exact .cons hi hs (ih v)

theorem Apply.fold (u : Apply r P U Q) (h : Input P r) :
    Q.q=P.q ∧ Input Q r ∧ (Far Q r ↔ Far P r ∨ Hit r U) := by
  induction u with
  | nil => exact ⟨rfl,h,by simp [Hit]⟩
  | @cons P Q i s V hi hs _ ih =>
    obtain ⟨eq,f,k⟩ := ih (h.addOne hi hs)
    refine ⟨eq,f,?_⟩
    have letter : Hit r ((i,s)::V) ↔ (2 ≤ i ∧ s=r) ∨ Hit r V := by
      simp only [Hit,List.mem_cons,Prod.mk.injEq]
      constructor
      · rintro ⟨j,m,l⟩
        rcases m with ⟨eqj,eqr⟩|g
        · exact .inl ⟨eqj ▸ l,eqr.symm⟩
        exact .inr ⟨_,g,l⟩
      rintro (⟨l,g⟩|⟨j,k,l⟩)
      · exact ⟨i,.inl ⟨rfl,g.symm⟩,l⟩
      exact ⟨j,.inr k,l⟩
    rw [k,farAdd hi hs,letter,or_assoc]

theorem wordLaw (hr : 2 ≤ r) (d : Stem.Handle P.q G 2) (h : Input P r) (u : Apply r P U Q) :
    Graph.Connected (Q.Edge G) Q.vertices ∧ Two Q.vertices (Q.Edge G) ∧
    Exact Q.vertices (Q.Edge G) (index r (Far P r ∨ Hit r U)) := by
  obtain ⟨eq,f,k⟩ := u.fold h
  have t : Stem.Handle Q.q G 2 := by rwa [eq]
  rw [← k]
  exact handleLaw hr t f

theorem wordBarrier (hr : 2 ≤ r) (d : Stem.Handle P.q G 2) (h : Input P r) (u : Apply r P U Q)
    (ap : 0 < a) (bp : 0 < b) (cop : Nat.Coprime a b)
    (g : HasPower Q.vertices (Q.Edge G) (1+(a:ℝ)/b)) :
    a=1 ∧ b=index r (Far P r ∨ Hit r U) := by
  have ex := (wordLaw hr d h u).2.2
  have un : Crossing.Units Q.vertices (Q.Edge G) r := by
    intro β _ p
    have occ := ex.unique.mp p
    unfold index at occ
    split at occ
    · exact .inr occ
    exact .inl occ
  have one := (un.numerator ap bp cop g).1
  refine ⟨one,?_⟩
  have eq := ex.unique.mp g
  rw [one,Nat.cast_one,power,add_right_inj] at eq
  have pos : 0 < index r (Far P r ∨ Hit r U) := by unfold index;split <;> omega
  have z := (div_eq_div_iff (by positivity) (by positivity)).mp eq
  rw [one_mul,one_mul] at z
  exact_mod_cast z.symm

end Rainbow.ArmClosure
