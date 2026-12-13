import Rainbow.Parameters
import Rainbow.Quotas
import Rainbow.Simultaneous
open Filter Finset
namespace Rainbow.ChainRate

theorem Sizes.restrict {m n a b d A : ℕ} (z : Sizes n a b d A) (mn : m ≤ n) :
    Sizes m a b d A := by
  have l : Real.log m ≤ Real.log n := by
    have sub : range m ⊆ range n := range_mono mn
    simpa using logCard_mono sub
  exact ⟨z.ap,z.ab,z.ad,z.ba,z.da,z.cap,z.cap',mn.trans z.order,
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left mn _)).trans z.med,
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left mn _)).trans z.tiny,
    z.ds,(Nat.mul_le_mul_left _ mn).trans z.width,
    (mul_le_mul_of_nonneg_left (add_le_add_left l 1) (Nat.cast_nonneg A)).trans z.logs⟩

/-- One realizable vector. Each realization contains the seed in the
deepest layer, before the attachment lengths and trees are specified. -/
theorem forcing (h : ℕ) (hh : 3 ≤ h) :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop,
      let n := ⌊rate k/L⌋₊
      ∃ w : Fin k → ℕ, (∑ i, w i) = n.choose 2 ∧
        (∃ c : Fin n → Fin n → Fin k, Matches w c) ∧
        ∀ c : Fin n → Fin n → Fin k, Matches w c → Fork c (layer c h univ h) h := by
  obtain ⟨L,hl,par⟩ := parameters (cost h+160*h^3)
  refine ⟨L,hl,?_⟩
  filter_upwards [par] with k g
  let n := ⌊rate k/L⌋₊
  obtain ⟨a,b,d,hk,hn,bk,save,sz⟩ := g
  let A := n^2/k+1
  obtain ⟨w,B,D,ws,all,med,tiny,mb,mt⟩ := distribute_two k n a b sz.ab hk hn bk
  refine ⟨w,ws,any_budget hk w ws,?_⟩
  rintro c ⟨sc,hc⟩
  have small (i) (hi : i ∈ D) : mass c univ {i} ≤ 2*a :=
    (hc i).le.trans (Nat.mul_le_mul_left _ (tiny _ hi))
  have H : Caps c univ B b A := ⟨sc,sz.ap.trans sz.ab,sz.cap',
    fun i => (hc i).le.trans (Nat.mul_le_mul_left _ (all i)),
    fun i hi => (hc i).le.trans (Nat.mul_le_mul_left _ (med i hi))⟩
  have K : Caps c univ D d A := ⟨sc,sz.ap.trans sz.ad,sz.cap,H.all,
    fun i hi => (small i hi).trans (Nat.mul_le_mul_left _ sz.ad)⟩
  have tot (I : Finset (Fin k)) : mass c univ I = 2*∑ i ∈ I, w i := by
    rw [mass_sum,mul_sum]
    exact sum_congr rfl fun i _ => hc i
  let S := layer c h univ h
  have sub : S ⊆ univ := subset_univ _
  have wide : S.card ≤ n := by simpa using card_le_card sub
  apply force_fork (H.sub sub Subset.rfl) hh
    (fun i hi => (mass_mono sub Subset.rfl).trans (small i hi)) (sz.restrict wide)
  · have lm := layer_mass (peel H hh) h
    have bp := H.pos
    linarith only [tot B,lm,mb,Nat.mul_lt_mul_of_pos_right save bp,
      Nat.zero_le (k/4*b),Nat.zero_le (h^3*b^2)]
  · have lm := layer_mass (peel K hh) h
    linarith only [tot D,lm,mt,Nat.mul_lt_mul_of_pos_right save sz.ap,
      Nat.zero_le (k/4*a),Nat.mul_le_mul_left (40*h^3) sz.ds]
end Rainbow.ChainRate
