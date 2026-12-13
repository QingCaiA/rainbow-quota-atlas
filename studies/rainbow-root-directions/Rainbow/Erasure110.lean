import Rainbow.Law110

open Finset
namespace Rainbow.Directions
open Packing
variable {m k n x r t f N : ℕ} {p : Pattern}

def Possible (p : Pattern) (m k n t f : ℕ) :=
  ∀ e : Fin k → ℕ, (∑ i,e i) = n.choose 2 →
    ∃ c : Fin n → Fin n → Fin k, Matches e c ∧
      ∃ S : Finset (Fin n), ∃ F : Finset (Fin k), n-S.card ≤ t ∧ F.card ≤ f ∧
        ∀ T P, Copies c S p m T P → ¬ Disjoint P F

def Tail (p : Pattern) (m k t f N : ℕ) := ∀ n ≥ N, Possible p m k n t f
noncomputable def start (p : Pattern) (m k t f : ℕ) := sInf {N | Tail p m k t f N}

lemma minimum (g : Tail p m k t f N) : IsLeast {b | Tail p m k t f b} (start p m k t f) :=
  ⟨Nat.sInf_mem ⟨N,g⟩,fun _ b => Nat.sInf_le b⟩

lemma colours (valid : Valid p) (mp : 1 ≤ m) (xp : 1 ≤ x) (fit : x^p.r ≤ k)
    (enough : k ≤ max 1 (m+f-1)*x^power p (m+f)) :
    Tail p m k t f ((8*p.r+12)*k*x) := by
  intro n hn e he
  by_cases one : m+f=1
  · have eq : m=1 := by omega
    obtain ⟨c,mt,q⟩ := largeOrders valid xp fit mp
      (by rwa [show m+f=m by omega] at enough) n hn e he
    exact ⟨c,mt,univ,∅,by simp,by simp,fun T P u => (q T P u).elim⟩
  rw [max_eq_right (show 1 ≤ m+f-1 by omega)] at enough
  obtain ⟨c,mt,B,size,all⟩ := upperCover valid.1 xp fit hn (by omega : 1 ≤ m+f-1)
    (link:=Mode p (m+f)) enough e he
  obtain ⟨F,fb,num⟩ := exists_subset_card_eq (min_le_right f B.card)
  refine ⟨c,mt,univ,F,by simp,by omega,?_⟩
  intro T P g clean
  have hit := g.hit valid (b:=Mode p (m+f)) (by
    intro h;exact (Bool.and_eq_true _ _ |>.mp h).1) all
  have sub : P ∩ B ⊆ B \ F := fun _ i =>
    mem_sdiff.mpr ⟨(mem_inter.mp i).2,disjoint_left.mp clean (mem_inter.mp i).1⟩
  have l := hit.trans (card_le_card sub)
  rw [card_sdiff fb] at l
  omega

lemma vertices (valid : Valid p) (mp : 1 ≤ m) (xp : 1 ≤ x) (fit : x^p.r ≤ k)
    (enough : 2*k ≤ t*x^p.r) :
    Tail p m k t f ((8*p.r+12)*k*x) := by
  intro n hn e he
  have pr := valid.1
  obtain ⟨c,mt,Z,_,all⟩ := nestedCuts (by omega : 1 ≤ p.r) xp fit hn e he
  obtain ⟨bound,_,key,_⟩ := all _ le_rfl (by omega)
  have num := le_of_mul_le_mul_right (bound.trans enough) (by positivity : 0 < x^p.r)
  refine ⟨c,mt,univ \ Z p.r,∅,?_,by simp,?_⟩
  · rw [card_sdiff (subset_univ _),card_univ,Fintype.card_fin];omega
  intro T P g _
  cases g with
  | empty => omega
  | add _ a _ _ =>
    obtain ⟨_,_,b,_⟩ := a.core valid (b:=false) (by simp)
    cases b with
    | @one v T I twin =>
      obtain ⟨s,g⟩ := twin.expand (subset_univ _)
      exact (mem_sdiff.mp (s twin.root)).2 (key v _ _ g)

noncomputable def weight (p : Pattern) (t s x : ℕ) :=
  max ((t+1)*x^p.r) (s*x^power p s)

set_option maxHeartbeats 1000000 in
theorem defeats (valid : Valid p) (mp : 1 ≤ m) (xp : 1 ≤ x)
    (light : unit p*weight p t (m+f) x ≤ k) (lo : 20*k ≤ n) (hi : n ≤ space p.r*k*x) :
    ¬ Possible p m k n t f := by
  let s := m+f
  let a := power p s
  let D := fee p.r p.h
  have sp : 1 ≤ s := by unfold s;omega
  obtain ⟨dp,cheap,up,le,_⟩ := rate p s
  have pay : unit p*(s*x^a) ≤ k := (Nat.mul_le_mul_left _ (le_max_right ..)).trans light
  have ok := (Nat.mul_le_mul cheap ((Nat.pow_le_pow_right xp le).trans
    (Nat.le_mul_of_pos_left _ sp))).trans pay
  obtain ⟨e,sum,_,w⟩ := shared xp ok lo hi
  rintro possible
  obtain ⟨c,mt,S,F,loss,num,no⟩ := possible e sum
  have v : D*(n-S.card+p.h*m)*x^p.r ≤ k := by
    have z : max (t+1) s*x^p.r ≤ weight p t s x := by
      rw [max_mul_of_nonneg _ _ (Nat.zero_le _)]
      exact max_le_max le_rfl (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right xp (by omega)))
    have u : n-S.card+p.h*m ≤ (p.h+1)*max (t+1) s := by
      rw [add_mul,one_mul]
      have b := Nat.mul_le_mul_left p.h ((show m ≤ s by unfold s;omega).trans (le_max_right (t+1) s))
      omega
    apply le_trans _ light
    apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left D u)).trans
    rw [← mul_assoc, mul_assoc (D*(p.h+1))]
    exact Nat.mul_le_mul_left _ z
  have bound (b i) (cost : b ≤ (p.h+1)*s) (pow : i ≤ a) : D*b*x^i ≤ k := by
    apply le_trans _ pay
    change D*b*x^i ≤ D*(p.h+1)*(s*x^a)
    rw [mul_assoc D b, mul_assoc D (p.h+1), ← mul_assoc (p.h+1)]
    exact Nat.mul_le_mul_left D (Nat.mul_le_mul cost (Nat.pow_le_pow_right xp pow))
  have main : D*(F.card+(p.h+1)*m)*x^(2*p.r+1) ≤ k := by
    apply bound _ _ _ le
    unfold s
    rw [mul_add]
    have := Nat.le_mul_of_pos_left f (by omega : 1 ≤ p.h+1)
    omega
  have extra (h : p.double = true) (_ : 1 ≤ m) :
      D*(F.card+p.h*(m-1))*x^(2*p.r+2) ≤ k := by
    rcases sp.eq_or_lt with one|two
    · unfold s at one
      rw [show F.card=0 by omega,show m=1 by omega];simp
    apply bound (F.card+p.h*(m-1)) (2*p.r+2)
    · have l := Nat.mul_le_mul_left p.h (show m-1 ≤ s by unfold s;omega)
      unfold s at *
      rw [add_mul,one_mul];omega
    simp [a,power,Mode,exponent,h,show 2 ≤ s by omega]
  obtain ⟨T,P,g,i⟩ := greedy valid w mt v main extra
  exact no T P g i

end Rainbow.Directions
