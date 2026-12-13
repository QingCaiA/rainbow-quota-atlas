import Rainbow.Start105
import Rainbow.Frame100

open Finset Filter
namespace Rainbow.Stem
open Spectrum Profile PruneRank Ranks Substitution
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
    {G : ℕ → ℕ → Prop} {c : V → V → C} {S H U : Finset V}
    {q r t x h n j : ℕ} {P : Profile}

/-- Only the shallow images have to survive the palette deletions.
A new child always has its parent among those images. -/
theorem extend (sym : ∀ a b, c a b = c b a) (d : Handle q G t)
    (seed : Fit c H (layer c h U h) (range t) (range (t+1)) G)
    (size : q*q ≤ h) (lo : t+1 ≤ n) (hi : n ≤ q) (room : j+n ≤ h) :
    Fit c H (layer c h U j) (range t) (range n) G := by
  induction n,lo using Nat.le_induction generalizing j with
  | base =>
    obtain ⟨f,loc,inj,rain⟩ := seed
    refine ⟨f,?_,inj,rain⟩
    intro i m
    by_cases a : i ∈ range t
    · simpa only [if_pos a] using loc _ m
    rw [if_neg a]
    apply layer_nested c h U (by omega : j ≤ h)
    simpa only [if_neg a] using loc _ m
  | succ n l ih =>
    obtain ⟨f,loc,inj,rain⟩ := ih (by omega) (j:=j+1) (by omega)
    obtain ⟨v,m,e⟩ := d.prev n (by omega) hi
    have light : v ∉ range t := by
      have := d.tail _ hi l _ m e
      simp only [mem_range];omega
    have good : f v ∈ layer c h U (j+1) := by
      simpa only [if_neg light] using loc v (mem_range.mpr m)
    let T := range n
    have nt : T.card = n := card_range _
    let F := (T ×ˢ T).image fun p => c (f p.1) (f p.2)
    have fs : F.card ≤ h := card_image_le.trans ((card_product T T).le.trans
      ((Nat.mul_le_mul (by omega : T.card ≤ q) (by omega : T.card ≤ q)).trans size))
    obtain ⟨y,hy,out,safe⟩ := layer_next good (T.image f) F (card_image_le.trans (by omega)) fs
    have only (a) (ha : a ∈ T) (b) (hb : b ∈ T) :=
      d.unique n hi a (mem_range.mp ha) b (mem_range.mp hb)
    have keep (i) (hi : i ∈ T) : f i ∈ if i ∈ range t then H else layer c h U j := by
      by_cases a : i ∈ range t
      · simpa only [if_pos a] using loc i hi
      rw [if_neg a]
      apply layer_nested c h U (Nat.le_succ j)
      simpa only [if_neg a] using loc i hi
    rw [range_add_one]
    apply insertOne sym d.sym d.loop (show n ∉ range n by simp) (show n ∉ range t by simp only [mem_range];omega)
      only keep inj rain hy out
    intro z hz edge a ha b hb eq
    have same := d.unique n hi z (mem_range.mp hz) v m edge e
    subst z
    exact safe (mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,eq.symm⟩)

theorem assemble (hr : 2 ≤ r) (px : 1 ≤ x) (d : Handle P.q G t)
    (cap : ∀ a < P.m, P.len a ≤ height (range t) r (P.parent a))
    (supply : Reservoirs c S r x (budget r P.q P.m) (reserve P.q)) :
    Graph.Copy c P.vertices (P.Edge G) := by
  let h := rounds P.q
  let L := budget r P.q P.m
  let U := EvenScale.centres c S (r-1) L
  let H := EvenScale.centres c S r L
  have seed : Fit c H (layer c h U h) (range t) (range (t+1)) G :=
    initial supply.1.sym d (entrance hr px supply)
  obtain ⟨f,loc,inj,rain⟩ := extend supply.1.sym d seed
    (by unfold h rounds;omega) (j:=0) (n:=P.q) d.room le_rfl (by unfold h rounds;omega)
  refine attach (S:=S) (r:=r) supply.1.sym cap (by intro i _;unfold height;split <;> omega)
    ⟨f,?_,inj,rain⟩
  intro i hi
  by_cases a : i ∈ range t
  · simpa only [height,if_pos a] using loc i hi
  simpa only [height,if_neg a] using loc i hi

/-- The segment has one or two sites. Only one has to bear two longest arms.
Outside the segment the arms are strictly shorter and can even be absent. -/
theorem odd (hr : 2 ≤ r) (d : Handle P.q G t)
    (twin : ∃ i, P.Twin r i)
    (cap : ∀ a < P.m, P.len a ≤ height (range t) r (P.parent a)) :
    Exact P.vertices (P.Edge G) (2*r+1) := by
  obtain ⟨i,a⟩ := twin
  have up := fun {k} (hk : 1 ≤ k) =>
    PruneRank.upper hr (P.loop d.loop) (odd_conflict hr a) hk
  apply exactOf (C:=16*(r:ℝ)+11) (by positivity)
  · intro k hk
    obtain ⟨N,h,_⟩ := up hk
    exact ⟨N,h⟩
  obtain ⟨M,p,ev⟩ := supplyVector hr (budget r P.q P.m) (reserve P.q)
  refine ⟨M,p,?_⟩
  filter_upwards [ev,eventually_ge_atTop 1] with k z hk
  obtain ⟨x,px,b,e,v,_,all⟩ := z
  obtain ⟨N,u,hi⟩ := up hk
  have low : size r x < N := by
    by_contra! ge
    obtain ⟨c,sc,eq,free⟩ := u.1 _ ge e v
    exact free (assemble hr px d cap (all c ⟨sc,eq⟩))
  refine ⟨N,u,?_,?_⟩
  · simpa only [power,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using
      b.trans_lt (Nat.cast_lt (α:=ℝ) |>.mpr low)
  simpa only [power,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using hi

end Rainbow.Stem
