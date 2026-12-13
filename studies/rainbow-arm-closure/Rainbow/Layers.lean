import Rainbow.Indices
import Rainbow.Batches

open Finset
namespace Rainbow.Cascade
open Nested Long
variable {V C : Type*} [DecidableEq V] {c : V → V → C} {w : ℕ → ℕ}
  {S Y D : Finset V} {x y z : V} {j i : C} {p q : V → C} {rnk : V → ℕ} {v : ℕ}

structure Bands (c : V → V → C) (S Y : Finset V) (w : ℕ → ℕ) (v : ℕ) (rnk : V → ℕ) (j : C) (q p : V → C) : Prop where
  out : ∀ x ∈ S, x ∉ Y → ∀ y z, Blade c S x (y,z) → c x y = p x ∨ c x z = p x
  hub : ∀ x ∈ Y, ∀ y ∈ Y, ∀ z, Blade c S x (y,z) → Live w v rnk j q x y (c x y)
  sub : Y ⊆ S

lemma addPoint (sym : ∀ x y, c x y = c y x) (h : Bands c S Y w v rnk j q p)
    (fresh : x ∉ S) (sub : D ⊆ Y) (i a : C)
    (same : ∀ y ∈ S, y ∉ Y → ∀ z ∈ D, c y z = p y)
    (sep : ∀ y ∈ D, ∀ z ∈ Y, z ∉ D → Live w v rnk j q y z (c y z)) :
    Bands (extend c x (fun y => if y ∈ D then i else a)) (insert x S) Y w v rnk j q
      (fun y => if y=x then i else p y) := by
  let l := fun y => if y ∈ D then i else a
  let f := extend c x l
  have ne {u : V} (u0 : u ∈ S) : u ≠ x := fun e => fresh (e ▸ u0)
  have side (u v : V) (hu : u ∈ S) (out : u ∉ Y) (hv : v ∈ S)
      (b : Blade f (insert x S) u (v,x)) : f u v = p u := by
    have vd : v ∈ D := by
      by_contra vd
      apply b.second
      have ud : u ∉ D := fun q => out (sub q)
      simp [f,l,extend,ne hu,ne hv,vd,ud]
    simpa [f,extend,ne hu,ne hv] using same u hu out v vd
  refine ⟨?_,?_,h.sub.trans (subset_insert ..)⟩
  · intro u hu out v w b
    rcases mem_insert.mp hu with rfl|us
    · rw [if_pos rfl]
      by_cases d : v ∈ D
      · left; simp [extend,d]
      right
      by_cases e : w ∈ D
      · simp [extend,e]
      exact (b.spokes (by simp [extend,d,e])).elim
    rw [if_neg (ne us)]
    rcases mem_insert.mp b.left with hx|vs
    · change v=x at hx
      subst v
      have ws := (mem_insert.mp b.right).resolve_left b.lr.symm
      exact Or.inr (side u w us out ws (flip (esym sym _ _) b))
    rcases mem_insert.mp b.right with hx|ws
    · change w=x at hx
      subst w
      exact Or.inl (side u v us out vs b)
    change v ∈ S at vs
    change w ∈ S at ws
    simpa [extend,ne us,ne vs,ne ws] using h.out u us out v w (keep fresh us vs ws b)
  intro u hu v hv w b
  have us := h.sub hu
  have vs := h.sub hv
  have nu := ne us
  have nv := ne vs
  simp only [extend,if_neg nu,if_neg nv]
  rcases mem_insert.mp b.right with hx|ws
  · change w=x at hx
    subst w
    by_cases d : u ∈ D <;> by_cases e : v ∈ D
    · exact (b.second (by simp [extend,nu,nv,d,e])).elim
    · exact sep u d v hv e
    · rw [sym];exact (sep v e u hu d).flip
    · exact (b.second (by simp [extend,nu,nv,d,e])).elim
  exact h.hub u hu v hv w (keep fresh us vs ws b)




variable {u k s l n : ℕ}

def Layout (S : Finset V) (w : ℕ → ℕ) (u v s t : ℕ) (j : Fin k) (f : Cuts.Money k) :=
  ∃ (c : V → V → Fin k) (Y : Finset V) (rnk : V → ℕ) (p q : V → Fin k),
    (∀ x y, c x y = c y x) ∧
    (∀ l, mass c S {l} = 2*(f l + if l=j then toll v s else 0)) ∧
    Bands c S Y w v rnk j q p ∧ (∀ y ∈ Y, rnk y < u) ∧
    (∀ d ≤ u, d ≤ s ∨ v ≤ d → (front Y rnk d).card = d) ∧
    (∀ y ∈ Y, ∀ z ∈ Y, rnk y < rnk z → (rnk y < s ∨ v ≤ rnk z) →
      c y z = if rnk z < v then j else q z) ∧
    ∀ y ∈ S, y ∉ Y → ∀ z ∈ front Y rnk t, c y z = p y

set_option maxHeartbeats 750000 in
theorem build (j : Fin k) (sv : s ≤ v) (gap : ∀ i, w i ≤ s ∨ v ≤ w i)
    {f : Cuts.Money k} (pl : Ledger w u v s l n f) (S : Finset V) (hu : S.card = u+n) :
    l ≤ u ∧ Layout S w u v s l j f := by
  induction pl generalizing S with
  | base p =>
    obtain ⟨c,r,q,sc,m,lt,card,b,sep⟩ := centre j sv p S hu
    exact ⟨le_rfl,c,S,r,q,q,sc,m,⟨fun _ h n => (n h).elim,
      fun y hy z hz x t => .inl (b y hy z hz x t),Subset.rfl⟩,lt,card,sep,
      fun _ h n => (n h).elim⟩
  | @step l d y g _ le ok i a ih =>
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < S.card by omega)
    let T := S.erase z
    have ht : T.card = u+y := by have := card_erase_add_one hz;unfold T;omega
    have fresh : z ∉ T := by simp [T]
    obtain ⟨lu,c,Y,r,p,q,sc,m,h,lt,card,sep,all⟩ := ih T ht
    obtain ⟨b,rfl⟩ := ok
    let D := front Y r (w b)
    have ds : D ⊆ Y := filter_subset _ _
    have du := le.trans lu
    have dc : D.card = w b := card _ du (gap b)
    have cut (x) (hx : x ∈ D) (t) (mt : t ∈ Y) (out : t ∉ D) :
        Live w v r j q x t (c x t) := by
      have rx := (mem_filter.mp hx).2
      have rt : w b ≤ r t := le_of_not_gt fun e => out (mem_filter.mpr ⟨mt,e⟩)
      exact .inr (.inl ⟨b,rx,rt,sep x (ds hx) t mt (rx.trans_le rt)
        ((gap b).imp (rx.trans_le ·) (·.trans rt))⟩)
    have old (x) (hx : x ∈ T) (o : x ∉ Y) (t) (mt : t ∈ D) :=
      all x hx o t (front_le le mt)
    have mark := addPoint sc h fresh ds i a old cut
    rw [show S = insert z T from (insert_erase hz).symm]
    refine ⟨du,_,_,_,_,_,esym sc _ _,?_,mark,lt,card,?_,?_⟩
    · intro t
      rw [mass_step c fresh (ds.trans h.sub),m,dc,ht]
      dsimp only
      omega
    · intro x hx t mt l g
      have nx : x ≠ z := fun e => fresh (e ▸ h.sub hx)
      have nt : t ≠ z := fun e => fresh (e ▸ h.sub mt)
      simpa [Nested.extend,nx,nt] using sep x hx t mt l g
    intro x hx out t mt
    have nt : t ≠ z := fun e => fresh (e ▸ h.sub (ds mt))
    rcases mem_insert.mp hx with rfl|xt
    · simp [Nested.extend,D,mt]
    simp [Nested.extend,show x ≠ z from fun e => fresh (e ▸ xt),nt,old x xt out t mt]

end Rainbow.Cascade
