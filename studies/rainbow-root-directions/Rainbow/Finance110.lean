import Rainbow.Levels110
import Rainbow.Grid

/- Adapted from Reservoir and Grid. The local list length h is independent of
the highest requested depth r. The aspect ratio absorbs the pruning loss. -/
open Finset
namespace Rainbow.Directions
open Packing Long
variable {n k r d h L R x : ℕ} {e : Fin k → ℕ}
  {c : Fin n → Fin n → Fin k} {S : Finset (Fin n)} {F : Finset (Fin k)}

theorem supply (hk : 1 ≤ k) (dr : d ≤ r) (pd : 1 ≤ d) (pl : 1 ≤ L) (pr : 1 ≤ R)
    (hroom : h+1 ≤ budget r d) (st : Stock r d L R n e) (mt : Matches e c)
    (wide : radius r (h+1) ≤ R)
    (loss : n-S.card ≤ widthAt L R d) (few : F.card < L) :
    3*widthAt L R d < (pool c S F h d).card := by
  let j : Fin k := ⟨0,hk⟩
  let G := insert j F
  let b := mask c G j
  have jg : j ∈ G := mem_insert_self ..
  have size : G.card ≤ L := (card_insert_le ..).trans few
  have sym (x y) : b x y = b y x := by simp only [b,mask,mt.1 x y]
  have cost : L*ceilingAt L R d = peak L R d := by
    unfold ceilingAt bulk scale peak
    rw [mul_assoc L (R^_),← pow_add,show 4*d+2+4=4*d+6 by omega]
    ring
  have cap (i) : mass b S {i} ≤ 2*peak L R d := by
    apply (mass_mono (subset_univ S) Subset.rfl).trans
    rw [← cost,show b = mask c G j from rfl,mask_mass jg]
    split_ifs
    · exact (capMass mt st.2.1 G).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ size))
    · exact Nat.zero_le _
    rw [mt.2]
    exact Nat.mul_le_mul_left _ ((st.2.1 i).trans (Nat.le_mul_of_pos_left _ pl))
  have nd : n ≤ scale L R (4*d+4) := st.1
  have sb : S.card ≤ n := by simpa using card_le_univ S
  have group (i : ℕ) (hi : i ≤ d) (pos : 1 ≤ i) :
      ∃ B : Finset (Fin k), (∀ l ∈ B, mass b S {l} ≤ 2*amount L R d i) ∧
      2*((coefficient r+4)*bulk L R d*amount L R d i) ≤ mass b S B := by
    obtain ⟨B,len,same⟩ := st.2.2 i hi pos
    have eq (l) (hl : l ∈ B \ G) : mass b univ {l} = 2*amount L R d i := by
      obtain ⟨m,u⟩ := mem_sdiff.mp hl
      have ne : l ≠ j := fun q => u (q.symm ▸ jg)
      rw [show b = mask c G j from rfl,mask_mass jg,if_neg ne,if_neg u,mt.2,same l m]
    refine ⟨B \ G,fun l a => (mass_mono (subset_univ S) Subset.rfl).trans_eq (eq l a),?_⟩
    have before : mass b univ (B \ G) = (B \ G).card*(2*amount L R d i) := by
      rw [mass_sum,sum_congr rfl eq,sum_const,smul_eq_mul]
    have num : (coefficient r+5)*bulk L R d ≤ (B \ G).card := by
      have l : L ≤ bulk L R d := Nat.le_mul_of_pos_right _ (by positivity : 0 < R^(4*d+2))
      have u := card_le_card (show B ∩ G ⊆ G from inter_subset_right)
      have := card_sdiff_add_card_inter B G
      rw [len] at this
      linarith only [this,u,size,l,show 0 ≤ bulk L R d from Nat.zero_le _]
    have price : (n-S.card)*n ≤ bulk L R d*amount L R d i := by
      apply (Nat.mul_le_mul loss nd).trans
      unfold widthAt bulk amount
      apply pairMono pr;omega
    have drop := mass_drop sym (B \ G) (subset_univ S)
    have a (v) (_ : v ∈ univ \ S) : (nbr b univ (B \ G) v).card ≤ n := by
      simpa using card_le_univ (nbr b univ (B \ G) v)
    have z := sum_le_sum a
    rw [sum_const,smul_eq_mul,card_sdiff (subset_univ S),card_univ,Fintype.card_fin] at z
    rw [before] at drop
    linarith only [z,price,drop,Nat.mul_le_mul_right (2*amount L R d i) num]

  have z := levels pd dr pl pr wide hroom (show Rich b S r d L R from
    ⟨sb.trans nd,sym,cap,group⟩)
  apply z.trans_le
  apply card_le_card
  intro x m
  have w := member.mp m
  exact member.mpr ⟨w.1,relax (subset_insert ..) (unmerge w.2)⟩

noncomputable def levy (r h : ℕ) := 2*((r+1)*(coefficient (r+h)+6))
noncomputable def aspect (r h : ℕ) := 2*levy r h*space r + (radius (r+h) (h+1))^2
noncomputable def dilate (r h : ℕ) := 4*aspect r h
noncomputable def initial (r h : ℕ) := levy r h*dilate r h^(2*r+1)
noncomputable def price (r h : ℕ) := 2*levy r h*dilate r h^(2*r+1)
lemma levyPos (r h : ℕ) : 4 ≤ levy r h := by
  unfold levy
  linarith only [Nat.zero_le (r*coefficient (r+h)),Nat.zero_le (coefficient (r+h)),Nat.zero_le r]

lemma initialPos (r h : ℕ) : 1 ≤ initial r h := by
  have := levyPos r h
  unfold initial dilate aspect space
  exact show 0 < _ from by positivity

lemma fund (pl : 1 ≤ L) (pr : 1 ≤ R)
    (pay : levy r h*bulk L R r ≤ k) (lo : 20*k ≤ n) (fit : n ≤ scale L R (4*r+4)) :
    ∃ e : Fin k → ℕ, (∑ i,e i) = n.choose 2 ∧
      (∃ c : Fin n → Fin n → Fin k, Matches e c) ∧
      ∀ d ≤ r, Stock (r+h) d (shift L R r d) R n e := by
  let D := bulk L R r
  let M := (coefficient (r+h)+6)*D
  have dp : 0 < D := by unfold D bulk scale;positivity
  have hk : 4*D ≤ k := (Nat.mul_le_mul_right _ (levyPos r h)).trans pay
  have enough : 2*((r+1)*M) ≤ k := by
    unfold M D
    simpa only [levy,mul_assoc] using pay
  have small (i : ℕ) (hi : i < r+1) : amount L R r i ≤ k :=
    ((amountLe pr r (show i ≤ r by omega)).trans_eq (amountLast L R r)).trans
      (show D ≤ k by omega)
  have eq : scale L R (4*r+4)^2 = D*ceilingAt L R r := by
    have v : scale L R (4*r+4) = D*R^2 := by unfold D bulk scale;rw [mul_assoc,← pow_add]
    rw [v,mul_pow,← pow_mul]
    change D^2*R^4 = D*(D*R^4)
    ring
  have room : 3*n^2 < k*ceilingAt L R r := by
    apply (Nat.mul_le_mul_left 3 ((Nat.pow_le_pow_left fit 2).trans_eq eq)).trans_lt
    rw [← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by unfold ceilingAt bulk scale;positivity)
  obtain ⟨e,B,sum,_,cap,groups⟩ := finance (amount L R r) (p:=k) (by omega) le_rfl lo enough small room
  refine ⟨e,sum,any_budget (by omega) e sum,?_⟩
  intro d dr
  obtain ⟨a,b,g⟩ := reindex dr L R
  refine ⟨by rwa [b],by unfold ceilingAt;rw [a];exact cap,?_⟩
  intro i hi _
  rw [a,g]
  exact ⟨B _,groups (r-d+i) (by omega)⟩

structure Board (r h k n x L R : ℕ) : Prop where
  pl : 1 ≤ L
  pr : 1 ≤ R
  wide : radius (r+h) (h+1) ≤ R
  hi : R^2 ≤ dilate r h*x
  pay : levy r h*bulk L R r ≤ k
  limit : k ≤ 2*levy r h*bulk L R r
  fit : n ≤ scale L R (4*r+4)

theorem board (xp : 1 ≤ x) (large : initial r h*x^(2*r+1) ≤ k) (fit : n ≤ space r*k*x) :
    ∃ L R, Board r h k n x L R := by
  have fp := levyPos r h
  have rp : 0 < aspect r h := by unfold aspect space;positivity
  obtain ⟨R,pr,lo,hi⟩ := squareAbove _ (Nat.mul_pos rp xp)
  rw [← mul_assoc] at hi
  change R^2 ≤ dilate r h*x at hi
  let W := levy r h*R^(4*r+2)
  have wp : 0 < W := by unfold W;positivity
  have wk : W ≤ k := by
    apply le_trans _ large
    unfold initial W
    rw [mul_assoc,← mul_pow,show 4*r+2=2*(2*r+1) by omega,pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hi _)
  let L := k/W
  have pl : 1 ≤ L := (Nat.le_div_iff_mul_le wp).mpr (by simpa)
  have eq : L*W = levy r h*bulk L R r := by unfold W bulk scale;ring
  have pay : levy r h*bulk L R r ≤ k := eq ▸ Nat.div_mul_le_self k W
  have bound : k ≤ 2*levy r h*bulk L R r := by
    have m := Nat.mod_add_div k W
    have b := Nat.mod_lt k wp
    have u := Nat.le_mul_of_pos_left W pl
    change k%W+W*L=k at m
    linarith only [m,b,u,eq]
  have top : radius (r+h) (h+1) ≤ R := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _)
    apply le_trans _ lo
    exact (Nat.le_add_left ..).trans (Nat.le_mul_of_pos_right _ xp)
  refine ⟨L,R,pl,pr,top,hi,pay,bound,?_⟩
  have eqFit : scale L R (4*r+4) = bulk L R r*R^2 := by unfold bulk scale;rw [mul_assoc,← pow_add]
  rw [eqFit]
  apply fit.trans
  unfold aspect at lo
  linarith only [Nat.mul_le_mul_right (space r*x) bound,Nat.mul_le_mul_left (bulk L R r) lo,Nat.zero_le (bulk L R r*(radius (r+h) (h+1))^2*x)]

lemma Board.rates (g : Board r h k n x L R) (dr : d ≤ r) :
    1 ≤ shift L R r d ∧
    k ≤ price r h*(widthAt (shift L R r d) R d*x^d) ∧
    k ≤ price r h*(shift L R r d*x^(2*d+1)) := by
  let l := shift L R r d
  have p := g.pl
  have u := g.pr
  have eq := (reindex dr L R).1
  have rate (a y : ℕ) (ha : a ≤ 2*r+1) (size : bulk l R d = y*(R^2)^a) :
      k ≤ price r h*(y*x^a) := by
    have big := g.limit
    rw [← eq,size] at big
    have s := levyPos r h
    have t : 1 ≤ dilate r h := show 0 < _ from by unfold dilate aspect space;positivity
    have b := Nat.pow_le_pow_left g.hi a
    rw [mul_pow] at b
    have w := b.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right t ha))
    unfold price
    linarith only [big,Nat.mul_le_mul_left (2*levy r h*y) w]
  refine ⟨show 0 < _ from by unfold shift scale;positivity,rate d _ (by omega) ?_,
    rate (2*d+1) _ (by omega) ?_⟩
  · unfold bulk widthAt amount scale
    rw [mul_assoc,← pow_mul,← pow_add,show 2*d+2+2*0+2*d=4*d+2 by omega]
  unfold bulk scale
  rw [← pow_mul,show 2*(2*d+1)=4*d+2 by omega]

end Rainbow.Directions
