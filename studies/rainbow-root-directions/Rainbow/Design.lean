import Rainbow.Bands107
import Rainbow.Pieces

open Finset
namespace Rainbow.Packing
open Cascade Long Nested Cuts
variable {k n r x d : ℕ}

lemma uniqueRank {V : Type*} [DecidableEq V] {Y : Finset V} {a : V → ℕ}
    {u v : V} {b : ℕ} (card : ∀ l ≤ b, (front Y a l).card = l)
    (hu : u ∈ Y) (hv : v ∈ Y) (lo : a u < b) (eq : a u = a v) : u = v := by
  by_contra ne
  let D := front Y a (a u)
  have p : u ∉ D := by simp [D,Cascade.front]
  have q : v ∉ insert u D := by simp [D,Cascade.front,eq,Ne.symm ne]
  have sub : insert v (insert u D) ⊆ front Y a (a u+1) :=
    insert_subset (mem_filter.mpr ⟨hv,by omega⟩) (insert_subset
      (mem_filter.mpr ⟨hu,by omega⟩) (front_le (Nat.le_succ _)))
  have t := card_le_card sub
  rw [card_insert_of_not_mem q,card_insert_of_not_mem p,card _ lo] at t
  have z : D.card = a u := card _ lo.le
  omega

lemma narrow {V C : Type*} [DecidableEq V] [DecidableEq C]
    {c : V → V → C} {Y S T : Finset V} {P : Finset C} {W : ℕ → ℕ}
    {a : V → ℕ} {p q : V → C} {j : C} {v : V} {b h : ℕ}
    (sym : ∀ u v, c u v = c v u) (tier : Bands c S Y W b a j q p)
    (mono : Monotone W) (all : ∀ y ∈ Y, a y < W h)
    (g : Twin c S (d+1) v T P) (le : d ≤ h) (base : b ≤ W (h-d)) :
    v ∈ Y ∧ a v < W (h-d) := by
  obtain ⟨_,_,_,_,I,_,l,t,_,dis,_⟩ := g
  have loc : v ∈ Y := by
    by_contra out
    exact disjoint_left.mp dis (payFirst tier l out) (payFirst tier t out)
  refine ⟨loc,?_⟩
  by_cases e : q v ∈ I
  · exact runWidth sym tier mono all t loc (disjoint_left.mp dis e) le base
  exact runWidth sym tier mono all l loc e le base

set_option maxHeartbeats 1500000 in
theorem square (hr : 1 ≤ r) (xp : 1 ≤ x) (fit : x^r ≤ k)
    (hn : (8*r+12)*k*x ≤ n) (e : Money k) (sum : (∑ i, e i) = n.choose 2)
    (j : Fin k) (pay : 4*k^2 ≤ e j*x^(2*r)) :
    ∃ c : Fin n → Fin n → Fin k, Matches e c ∧
      ∀ T P, Piece c univ r true T P → j ∈ P := by
  let s := k/x^r+1
  let M := k*x
  let N := 8*M
  let w := fun i : ℕ => s*x^i
  let h := r-1
  let W := fun i : ℕ => if i ≤ s then i else w (i-(s+1))
  have pr : 0 < x^r := by positivity
  have hk := pr.trans_le fit
  have sp : 0 < s := Nat.succ_pos _
  have km : k ≤ M := Nat.le_mul_of_pos_right k xp
  have a : k ≤ s*x^r := by
    unfold s
    rw [Nat.succ_mul]
    exact (show k < k/x^r*x^r+x^r from Nat.lt_div_mul_add pr).le
  have b : s*x^r ≤ 2*k := by unfold s;rw [Nat.succ_mul];have := Nat.div_mul_le_self k (x^r);omega
  have pos (i) : 0 < w i := by unfold w;positivity
  have mono : Monotone w := fun _ _ z => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right xp (by omega))
  have sv : s ≤ w 0 := by simp [w]
  have read (i) : W (s+1+i) = w i := by simp [W,show ¬s+1+i ≤ s by omega]
  have mid : W (s+1) = w 0 := read 0
  have gap (i) : W i ≤ s ∨ w 0 ≤ W i := by
    unfold W
    split
    · exact .inl (by assumption)
    exact .inr (mono (Nat.zero_le _))
  have mw : Monotone W := by
    intro i j ij
    unfold W
    split_ifs with a b
    · exact ij
    · exact a.trans (sv.trans (mono (Nat.zero_le _)))
    · omega
    exact mono (by omega)
  have eq : w h*x = s*x^r := by
    unfold w
    rw [mul_assoc,← pow_succ,show h+1=r by unfold h;omega]
  have room : w h ≤ 2*k := (Nat.le_mul_of_pos_right _ xp).trans (eq.le.trans b)
  have size : w h + (N+h*N+2*M) ≤ n := by
    change (8*r+12)*k*x ≤ n at hn
    unfold N M h
    unfold h at room
    unfold M at km
    linarith only [Nat.mul_le_mul_right (8*(k*x)) (Nat.sub_le r 1),hn,room,km,
      Nat.zero_le (k*x)]
  let y := n-(w h+h*N+2*M)
  have ny : N ≤ y := by unfold y;omega
  have len : n = w h+(y+h*N+2*M) := by unfold y;omega
  have big : k*k ≤ y*w h := by
    have my : k*x ≤ y := by unfold N M at *;omega
    linarith only [Nat.mul_le_mul_right (w h) my,Nat.mul_le_mul_left k (a.trans_eq eq.symm)]
  have ratio (i) : k*w (i+1) ≤ N*w i := by
    have e : w (i+1) = x*w i := by unfold w;rw [pow_succ];ring
    rw [e,← mul_assoc]
    exact Nat.mul_le_mul_right _ (show k*x ≤ 8*(k*x) by omega)

  have bn : 4*k ≤ N := by unfold N;omega
  have start : k*w 0 ≤ M*s := by simpa [w] using Nat.mul_le_mul_right s km

  have lock : toll (w 0) s ≤ e j := by
    have le : toll (w 0) s ≤ s^2 := by
      rw [show w 0=s by simp [w],toll,Nat.sub_self]
      linarith only [twice s,Nat.zero_le s,Nat.zero_le (s*s)]
    apply le_of_mul_le_mul_right _ (show 0 < x^(2*r) by positivity)
    apply (Nat.mul_le_mul_right _ le).trans
    apply le_trans _ pay
    rw [mul_comm 2 r,pow_mul,← mul_pow]
    simpa [mul_pow] using Nat.pow_le_pow_left b 2
  obtain ⟨f,l,plan,paid⟩ := exchangeBank (W:=W) hk km ny bn ny sp sv start pos mono ratio big
    (fun i hi => ⟨i,by simp [W,hi]⟩) (fun i => ⟨_,(read i).symm⟩) e sum len j lock
  obtain ⟨_,c,Y,g,p,q,sc,count,band,all,card,edge,_⟩ := build j sv gap plan
    (univ : Finset (Fin n)) (by simpa using len)
  refine ⟨c,⟨sc,fun i => by rw [count,paid]⟩,?_⟩
  have ws : w 0 = s := by simp [w]
  have loc (v T P) (m : Twin c univ r v T P) : v ∈ Y ∧ g v < s := by
    have z : W (s+1+h-h) = w 0 := by rw [Nat.add_sub_cancel,mid]
    rw [← read h] at all
    rw [show r=h+1 by unfold h;omega] at m
    have a := narrow sc band mw all m (show h ≤ s+1+h by omega) z.ge
    rwa [z,ws] at a
  have sep (u v) (hu : u ∈ Y) (hv : v ∈ Y) (lo : g u < s) (hi : g v < s)
      (lt : g u < g v) : c u v = j := by rw [edge u hu v hv lt (.inl lo),if_pos (hi.trans_le sv)]
  intro T P m
  cases m with
  | @two u v A B I J a b dis _ _ _ =>
    obtain ⟨hu,lo⟩ := loc u A I a
    obtain ⟨hv,hi⟩ := loc v B J b
    have ne : u ≠ v := fun e => disjoint_left.mp dis a.root (e.symm ▸ b.root)
    have diff : g u ≠ g v := fun eq => ne (uniqueRank
      (fun l hl => card l (hl.trans (sv.trans (mono (Nat.zero_le h)))) (.inl hl)) hu hv lo eq)
    have colour : c u v = j := (lt_or_gt_of_ne diff).elim (sep u v hu hv lo hi)
      (fun t => (sc u v).trans (sep v u hv hu hi lo t))
    rw [colour];exact mem_insert_self ..

end Rainbow.Packing
