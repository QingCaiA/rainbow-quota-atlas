import Rainbow.Walk92
import Rainbow.Teams92

open Finset Filter
namespace Rainbow.Ranks
open Long (Run Supply Clear Gate)
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T X Y Z : Finset V} {B D F P Q : Finset C} {c : V → V → C}
  {v w z : V} {b A h a t r i j s d L k n m x M : ℕ}

variable {o : Board c S (r+1) L a}

lemma arrive (sc : ∀ u v, c u v = c v u) (b : Ladder c S r h o)
    (bad : Short c S r) (big : 2*a+6*r+3 ≤ h) (p : 1 ≤ i) (l : i ≤ r) :
    ∃ v ∈ b.team i, Reach o b.z i v := by
  classical
  let G := fun j => (b.team j).filter (Reach o b.z j)
  have bound (t j : ℕ) (e : t+j=r) (pj : 1 ≤ j) :
      (b.team j).card ≤ 2*(G j).card := by
    induction t generalizing j with
    | zero =>
      rw [zero_add] at e
      subst j
      have inc : b.team r ⊆ G r := by
        intro v hv
        have rank := b.atRank _ pj le_rfl _ hv
        have vs := supplied (o.arm v (by omega))
        obtain ⟨_,_,k⟩ := b.close _ pj le_rfl _ hv
        exact mem_filter.mpr ⟨hv,0,v,by omega,rank,_,_,.nil vs,
          by simpa using k.1,disjoint_empty_left _⟩
      have := card_le_card inc;omega
    | succ t ih =>
      have pos : j < r := by omega
      have recu := ih (j+1) (by omega) (by omega)
      have sub : G j ⊆ b.team j := filter_subset _ _
      apply le_of_not_gt
      intro sm
      have less : (b.team j).card ≤ 2*(b.team j \ G j).card := by rw [card_sdiff sub];omega
      obtain ⟨v,hv,k⟩ := descend sc b bad big pj pos sdiff_subset (filter_subset _ _) less recu
        (fun _ hw => (mem_filter.mp hw).2)
      exact (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨(mem_sdiff.mp hv).1,k⟩)
  have g := bound (r-i) i (by omega) p
  have := card_pos.mpr (b.alive i p l)
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (G i).card by omega)
  exact ⟨v,mem_filter.mp hv⟩

lemma closeEnds (sc : ∀ u v, c u v = c v u) (bad : Short c S r)
    (room : 6*r+1 ≤ L) (p : Run c S n v w T P)
    (x : Supply c S v i L) (y : Supply c S w j L) (lo : 2*r < n+j+i) : False := by
  have := p.count
  have := bad _ _ _ _ _ p
  obtain ⟨z,Y,Q,g,_,_⟩ := continueAt p y (X:=∅) (F:=∅) (by rw [card_empty];omega)
    (by rw [card_empty];omega) (disjoint_empty_right _) (disjoint_empty_right _)
  have := g.count
  have := bad _ _ _ _ _ g
  obtain ⟨_,_,_,t,_,_⟩ := continueAt (g.reverse sc) x (X:=∅) (F:=∅) (by rw [card_empty];omega)
    (by rw [card_empty];omega) (disjoint_empty_right _) (disjoint_empty_right _)
  exact (not_lt_of_ge (bad _ _ _ _ _ t)) lo

theorem connect (hr : 2 ≤ r) (sc : ∀ u v, c u v = c v u) (b : Ladder c S r h o)
    (room : 6*r+1 ≤ L) (big : 2*a+6*r+3 ≤ h) : ¬ Short c S r := by
  intro bad
  have le : o.rank b.z ≤ r := Nat.le_of_lt_succ (o.lt b.z)
  obtain ⟨w,hw,n,v,len,rv,T,P,g,e,f⟩ := arrive sc b bad big b.pos le
  obtain ⟨out,i,t⟩ := b.close _ b.pos le _ hw
  have rank := b.atRank _ b.pos le _ hw
  have hit := o.hit (by omega : a ≤ h) rank.ge out t
  have := g.count
  have := bad _ _ _ _ _ g
  obtain ⟨m,l,Y,Q,p,d,q⟩ := (t.reverse sc).2 (T.erase w) P
    (card_erase_le.trans (by omega)) (by omega) (by simp)
    (fun a => disjoint_left.mp e (mem_of_mem_erase a) (mem_singleton_self _))
    (disjoint_right.mp f hit)
  have link := g.join p (fun u hu uy => Classical.byContradiction
    fun ne => disjoint_left.mp d uy (mem_erase.mpr ⟨ne,hu⟩)) q.symm
  exact closeEnds sc bad room link (o.arm v (by omega)) (o.arm b.z b.pos) (by omega)

noncomputable def reserveRows (r L : ℕ) := 2*(L+6*(r+1))+6*r+3
noncomputable def mult (r L : ℕ) := labels r (reserveRows r L)

lemma mult_pos (r L : ℕ) : 1 ≤ mult r L := labels_pos .. 

theorem arms (hr : 2 ≤ r) (px : 1 ≤ x) (st : Stock c S r x (mult r L)) :
    ∃ v ∈ S, Supply c S v r L := by
  by_contra! no
  obtain ⟨o⟩ := makeBoard (show 1 ≤ r by omega) (L:=L) (h:=L+6*(r+1)) (by omega)
    (fun v g => no v (supplied g) g)
  let o' : Board c S (r+1) L (L+6*(r+1)) :=
    ⟨o.rank,o.U,o.f,fun v => (o.lt v).trans (by omega),o.sz,o.out,o.first,o.arm,o.block⟩
  obtain ⟨b⟩ := stages hr px (h:=reserveRows r L) (by unfold reserveRows;omega) st o'
    (by unfold reserveRows;omega)
  obtain ⟨v,hv⟩ := b.alive r (by omega) le_rfl
  have eq : o.rank v = r := b.atRank r (by omega) le_rfl v hv
  exact (o.lt v).ne eq

theorem odd (hr : 2 ≤ r) (px : 1 ≤ x) (room : 6*r+1 ≤ L)
    (st : Stock c S r x (mult r L)) :
    ∃ n v w T P, 2*r+1 ≤ n ∧ Run c S n v w T P := by
  by_contra! no
  have bad : Short c S r := by
    intro n v w T P p
    exact le_of_not_gt (fun e => no n v w T P e p)
  have fail (v) (g : Supply c S v (r+1) L) : False :=
    closeEnds st.1 bad room (Run.nil (supplied g)) g g (by omega)
  obtain ⟨o⟩ := makeBoard (show 1 ≤ r+1 by omega) (L:=L) (h:=L+6*(r+1)) le_rfl fail
  obtain ⟨b⟩ := stages hr px (h:=reserveRows r L) (by unfold reserveRows;omega) st o
    (by unfold reserveRows;omega)
  exact connect hr st.1 b room le_rfl bad

end Rainbow.Ranks
