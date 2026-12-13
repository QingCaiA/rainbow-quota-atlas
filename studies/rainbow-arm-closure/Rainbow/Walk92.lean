import Rainbow.Bridge92

open Finset Filter
namespace Rainbow.Ranks
open Long (Run Supply Clear Gate)
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T X Y Z : Finset V} {B D F P Q : Finset C} {c : V → V → C}
  {v w z : V} {b A h a t r i j s d L k n m x M : ℕ}

lemma begins (p : Run c S n v w T P) : v ∈ S := by
  cases p with
  | nil a => exact a
  | step a _ _ _ _ _ => exact a

lemma supplied (p : Supply c S v n a) : v ∈ S := by
  obtain ⟨_,_,_,g,_,_⟩ := p ∅ ∅ (by simp) (by simp) (by simp)
  exact begins g

def Short (c : V → V → C) (S : Finset V) (r : ℕ) :=
  ∀ n v w T P, Run c S n v w T P → n ≤ 2*r

variable {o : Board c S (r+1) L a}

/-- End a real chain at v, keeping z and every colour on its list in reserve. -/
def Reach (o : Board c S (r+1) L a) (z : V) (j : ℕ) (v : V) :=
  ∃ n u, r ≤ j+n ∧ o.rank u = r ∧ Clear c S n u v {z} (o.f z)

lemma records (o : Board c S (r+1) L a) (bad : Short c S r) (z : V) (j : ℕ) (v : V) :
    ∃ (T : Finset V) (P : Finset C), T.card ≤ 4*r+1 ∧ P.card ≤ 6*r ∧
      (Reach o z j v → ∃ n u, r ≤ j+n ∧ o.rank u = r ∧
        Run c S n u v T P ∧ Disjoint T {z} ∧ Disjoint P (o.f z)) := by
  by_cases g : Reach o z j v
  · obtain ⟨n,u,b,e,T,P,p,d,f⟩ := g
    have := p.count
    have := bad _ _ _ _ _ p
    exact ⟨T,P,by omega,by omega,fun _ => ⟨n,u,b,e,p,d,f⟩⟩
  exact ⟨∅,∅,by simp,by simp,fun e => (g e).elim⟩

/- A lower vertex can send only a listed colour. Appending the entire
previous chain to the higher vertex's prohibitions protects all its colours. -/
set_option maxHeartbeats 1300000 in
lemma descend (sc : ∀ u v, c u v = c v u) (b : Ladder c S r h o)
    (bad : Short c S r) (big : 2*a+6*r+3 ≤ h) (p : 1 ≤ i) (l : i < r)
    (x : X ⊆ b.team i) (y : Y ⊆ b.team (i+1))
    (xs : (b.team i).card ≤ 2*X.card) (ys : (b.team (i+1)).card ≤ 2*Y.card)
    (rich : ∀ w ∈ Y, Reach o b.z (i+1) w) : ∃ v ∈ X, Reach o b.z i v := by
  choose T P vt cp info using records o bad b.z (i+1)
  let U := fun w => o.U w ∪ ((T w).erase w ∪ {b.z})
  let F := fun w => o.f w ∪ (P w ∪ o.f b.z)
  have sz (w) : (U w).card ≤ h ∧ (F w).card ≤ h := by
    constructor
    · exact (card_union_le ..).trans ((Nat.add_le_add (o.sz w).1 ((card_union_le ..).trans
        (Nat.add_le_add (card_erase_le.trans (vt w)) (card_singleton _).le))).trans (by omega))
    exact (card_union_le ..).trans ((Nat.add_le_add (o.sz w).2 ((card_union_le ..).trans
      (Nat.add_le_add (cp w) (o.sz b.z).2))).trans (by omega))
  obtain ⟨v,hv,w,hw,out,ne,j,t,g⟩ := b.link i p l X x Y y xs ys U F sz
  have le : o.rank v ≤ o.rank w := by
    rw [b.atRank _ p l.le _ (x hv),b.atRank (i+1) (by omega) l _ (y hw)];omega
  have hit := o.hit (by omega : a ≤ h) le (fun a => out (mem_union_left _ a)) t
  have free : j ∉ F w := g.resolve_left (not_not.mpr (mem_union_left _ hit))
  obtain ⟨n,u,len,ru,k,d,e⟩ := info w (rich _ hw)
  obtain ⟨m,m1,q⟩ := (t.reverse sc).2 ((T w).erase w ∪ {b.z}) (P w ∪ o.f b.z)
    (by apply le_trans (card_le_card (show (T w).erase w ∪ {b.z} ⊆ U w from subset_union_right));exact (sz w).1)
    (by apply le_trans (card_le_card (show P w ∪ o.f b.z ⊆ F w from subset_union_right));exact (sz w).2)
    (fun a => disjoint_left.mp d k.ends.2 ((mem_union.mp a).resolve_left (by simp))) (fun a => ne (mem_union_right _ a))
    (fun a => free (mem_union_right _ a))
  exact ⟨v,hv,n+m,u,by omega,ru,Clear.join k q d e⟩

end Rainbow.Ranks
