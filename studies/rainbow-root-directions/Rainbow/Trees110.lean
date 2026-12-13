import Rainbow.Pruning110
import Rainbow.Greedy

open Finset
namespace Rainbow.Directions
open Long Packing

/-- Rooted trees of doubled arms. Each added link has its own new midpoint. -/
inductive Shape
  | seed (d : ℕ)
  | add (p child : Shape)

noncomputable def depth : Shape → ℕ :=
  Shape.rec (motive:=fun _ => ℕ) (fun d => d) (fun _ _ a _ => a)

noncomputable def cost : Shape → ℕ :=
  Shape.rec (motive:=fun _ => ℕ) (fun d => 6*d+2) (fun _ _ a b => a+b+2)

noncomputable def Legal : Shape → Prop :=
  Shape.rec (motive:=fun _ => Prop) (fun d => 1 ≤ d)
    (fun p t a b => a ∧ b ∧ depth t < depth p)

lemma seedCost (d : ℕ) : cost (.seed d) = 6*d+2 := rfl
lemma sumCost (p t : Shape) : cost (.add p t) = cost p + cost t + 2 := rfl
lemma seedDepth (d : ℕ) : depth (.seed d) = d := rfl
lemma headDepth (p t : Shape) : depth (.add p t) = depth p := rfl
lemma legalStep (p t : Shape) : Legal (.add p t) = (Legal p ∧ Legal t ∧ depth t < depth p) := rfl

variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T U X Y : Finset V} {F G P Q : Finset C} {c : V → V → C}
  {v w : V} {h d i : ℕ} {p t : Shape}

inductive Tree (c : V → V → C) (S : Finset V) :
    Shape → V → Finset V → Finset C → Prop
  | seed {v d T P} : Twin c S d v T P → Tree c S (.seed d) v T P
  | add {p t v w z T P X Q} : Tree c S p v T P → Tree c S t w X Q →
      Disjoint T X → Disjoint P Q → z ∈ S → z ∉ T → z ∉ X →
      c v z ∉ P ∪ Q → c z w ∉ P ∪ Q → c v z ≠ c z w →
      Tree c S (.add p t) v (insert z (T ∪ X)) (insert (c v z) (insert (c z w) (P ∪ Q)))

lemma Tree.trunk (g : Tree c S p v T P) :
    v ∈ T ∧ T ⊆ S ∧ ∃ A ⊆ T, ∃ B ⊆ P, Twin c S (depth p) v A B := by
  induction g with
  | seed a => exact ⟨a.root,(a.expand Subset.rfl).1,_,Subset.rfl,_,Subset.rfl,a⟩
  | add _ _ _ _ zs _ _ _ _ _ l r =>
    obtain ⟨m,s,A,i,B,j,b⟩ := l
    exact ⟨mem_insert_of_mem (mem_union_left _ m),insert_subset zs (union_subset s r.2.1),
      A,i.trans (subset_union_left.trans (subset_insert ..)),B,
      j.trans (subset_union_left.trans ((subset_insert ..).trans (subset_insert ..))),b⟩

lemma Tree.size (g : Tree c S p v T P) : T.card ≤ cost p ∧ P.card ≤ cost p := by
  induction g with
  | seed a => rw [seedCost];have := a.size;constructor <;> omega
  | @add p t v w z T P X Q _ _ _ _ _ _ _ _ _ _ l r =>
    rw [sumCost]
    have := card_insert_le z (T ∪ X)
    have := card_insert_le (c v z) (insert (c z w) (P ∪ Q))
    have := card_insert_le (c z w) (P ∪ Q)
    have := card_union_le T X
    have := card_union_le P Q
    constructor <;> omega

lemma Tree.lift (g : Tree c S p v T P) (s : S ⊆ Y) : Tree c Y p v T P := by
  induction g with
  | seed a => exact .seed (a.expand s).2
  | add _ _ m n z a b e f k l r => exact .add l r m n (s z) a b e f k

lemma positive (g : Legal p) : 1 ≤ depth p := by
  induction p with
  | seed d => exact g
  | add p t l _ => rw [headDepth];rw [legalStep] at g;exact l g.1

lemma truncateTower (le : i ≤ d) (g : Tower c S F h d v) : Tower c S F h i v := by
  induction d generalizing i v with
  | zero => rwa [show i=0 by omega]
  | succ d ih =>
    rw [towerStep] at g
    cases i with
    | zero => exact g.1
    | succ i =>
      rw [towerStep]
      refine ⟨g.1,?_,?_⟩
      · intro U G u f o
        obtain ⟨_,_,_,b,j,k⟩ := g.2.1 U G u f o
        obtain ⟨_,_,_,a,l,r⟩ := truncate b le
        exact ⟨_,_,_,a,j.mono_left l,k.mono_left r⟩
      intro pos U G u f
      obtain ⟨z,x,y,m,k,l,t,a,b,e,j,r,w⟩ := g.2.2 (by omega) U G u f
      exact ⟨z,x,y,m,k,l,t,a,b,e,j,r,ih (by omega) w⟩

set_option maxHeartbeats 900000 in
theorem grow (legal : Legal p) (root : Tower c S F h (depth p) v)
    (room : U.card+cost p ≤ h) (ink : G.card+cost p ≤ h) (out : v ∉ U) :
    ∃ T P, Tree c S p v T P ∧ Disjoint T U ∧ Disjoint P (F ∪ G) := by
  induction p generalizing v U G with
  | seed d =>
    have pos := positive legal
    rw [seedDepth] at root pos
    have supply := (mem_roots.mp (subroots pos (member.mpr ⟨by
      cases d with
      | zero => omega
      | succ d => rw [towerStep] at root;exact root.1,root⟩))).2
    rw [seedCost] at room ink
    obtain ⟨T,P,a,u,f⟩ := twinAt supply (U:=U) (G:=G) (by omega) (by omega) out
    exact ⟨T,P,.seed a,u,f⟩
  | add p t l r =>
    rw [legalStep] at legal
    rw [sumCost] at room ink
    rw [headDepth] at root
    obtain ⟨T,P,left,u,f⟩ := l legal.1 root (by omega : U.card+cost p ≤ h)
      (by omega : G.card+cost p ≤ h) out
    let A := U ∪ T
    let B := G ∪ P
    have sz := left.size
    have av : A.card+cost t+2 ≤ h := by
      have a : A.card ≤ U.card+T.card := card_union_le ..
      omega
    have bv : B.card+cost t+2 ≤ h := by
      have b : B.card ≤ G.card+P.card := card_union_le ..
      omega
    have prev := legal.2.2
    have step : Hop c S F v h (Tower c S F h (depth p-1)) := by
      have := positive legal.2.1
      generalize depth p = d at root prev ⊢
      cases d with
      | zero => omega
      | succ d =>
        rw [towerStep] at root
        exact root.2.2 (by omega)
    obtain ⟨z,zs,w,_,_,zw,_,za,wa,e,g,diff,child⟩ := step A B (by omega) (by omega)
    let I := insert (c v z) (insert (c z w) B)
    have money : I.card+cost t ≤ h := by
      have m := card_insert_le (c v z) (insert (c z w) B)
      have n := card_insert_le (c z w) B
      unfold I;omega
    obtain ⟨X,Q,right,j,k⟩ := r legal.2.1 (truncateTower (by omega) child)
      (U:=insert z A) (G:=I) (by have := card_insert_le z A;omega) money (by
        simp only [mem_insert,not_or];exact ⟨zw.symm,wa⟩)
    simp only [A,B,I,mem_union,not_or,disjoint_insert_right,disjoint_union_right] at j k za e g
    have a := Tree.add left right j.2.2.symm k.2.2.2.2.symm zs za.2 j.1
      (by simp [e.2.2,k.2.1]) (by simp [g.2.2,k.2.2.1]) diff
    refine ⟨_,_,a,disjoint_insert_left.mpr ⟨za.1,disjoint_union_left.mpr ⟨u,j.2.1⟩⟩,?_⟩
    exact disjoint_insert_left.mpr ⟨by simp [e.1,e.2.1],disjoint_insert_left.mpr
      ⟨by simp [g.1,g.2.1],disjoint_union_left.mpr ⟨f,disjoint_union_right.mpr ⟨k.1,k.2.2.2.1⟩⟩⟩⟩

end Rainbow.Directions
