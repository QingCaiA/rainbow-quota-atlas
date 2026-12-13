import Rainbow.Schedule
open Finset
namespace Rainbow.Long
open Cuts Nested
variable {k x u v s t m N C r : ℕ}

inductive Base {k : ℕ} (v s : ℕ) : ℕ → Money k → Prop
  | ground {f} (p : Plan (v-s) f) : Base v s v f
  | grow {u f} (p : Base v s u f) (i : Fin k) :
    Base v s (u+1) (fun l => f l + if l=i then u else 0)

noncomputable def seed (u v s : ℕ) := edges (v-s) + bill v (u-v)

inductive Steps {k : ℕ} (u v s : ℕ) : ℕ → ℕ → Money k → Prop
  | base {f} (p : Base v s u f) : Steps u v s u 0 f
  | step {a t x f} (old : Steps u v s a x f) (le : t ≤ a) (ok : t ≤ s ∨ t = v ∨ t = u)
      (i j : Fin k) : Steps u v s t (x+1) (fun l =>
        f l + (if l=i then t else 0) + (if l=j then u+x-t else 0))

def Serve6 (u v s t x : ℕ) (P : Pool k) (C : ℕ) : Prop :=
  ∀ e : Money k, (∑ i, e i) = seed u v s + bill u x + C →
    ∃ f g, Steps u v s t x f ∧ P g ∧ ∀ i, e i = f i + g i

lemma units (N : ℕ) : ready (packets (k:=k) N 1) (N*1) := by
  intro e he
  exact ⟨e,by simpa using he,by simp⟩

lemma add6 {P : Pool k} {a : ℕ}
    (h : Serve6 u v s a x (withPackets P m t) (C+m*t))
    (le : t ≤ a) (ok : t ≤ s ∨ t = v ∨ t = u) (tu : t ≤ u)
    (pay : ∀ y ≥ x, k*(u+y-t)+(y+1)*t < seed u v s + bill u (y+1) + C + (x+m)*t) :
    Serve6 u v s t (x+m) P C ∨ (m = 0 ∧ Serve6 u v s a x P C) := by
  induction m generalizing P C with
  | zero =>
    right
    refine ⟨rfl,?_⟩
    intro e he
    obtain ⟨f,g,p,⟨z,b,hz,⟨w,ws,hw⟩,out⟩,eq⟩ := h e (by simpa using he)
    refine ⟨f,z,p,hz,fun i => ?_⟩
    have wi : w i = 0 := Nat.eq_zero_of_le_zero
      ((single_le_sum (f:=w) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans ws.le)
    simpa [out,hw,wi] using eq i
  | succ m ih =>
    let Q := withPackets P 1 t
    have hh : Serve6 u v s a x (withPackets Q m t) (C+t+m*t) := by
      intro e he
      obtain ⟨f,g,p,⟨z,b,hz,⟨w,ws,hw⟩,out⟩,eq⟩ := h e (by rw [Nat.succ_mul]; omega)
      obtain ⟨i,hi⟩ := afford (e:=w) (d:=0) (by rw [mul_zero,ws]; omega)
      have fit : 1 ≤ w i := hi
      refine ⟨f,g,p,⟨fun l => z l + if l=i then t else 0,fun l => spend w i 1 l*t,
        ⟨z,_,hz,⟨fun l => if l=i then 1 else 0,by simp,fun _ => rfl⟩,fun l => by
          by_cases d : l=i <;> simp [d]⟩,⟨spend w i 1,by have := spent fit;omega,fun _ => rfl⟩,?_⟩,eq⟩
      intro l
      rw [out,hw]
      have q := Nat.mul_le_mul_right t (refund fit l).le
      have q' := Nat.mul_le_mul_right t (refund fit l).ge
      rw [add_mul] at q q'
      by_cases d : l=i <;> simp only [d,if_true,if_false,one_mul,zero_mul] at q q' ⊢ <;> omega
    have aux : ∃ b, t ≤ b ∧ Serve6 u v s b (x+m) Q (C+t) := by
      rcases ih hh (fun y hy => by have a1 := pay y hy;rw [← add_assoc x,Nat.succ_mul (x+m)] at a1;omega) with r | ⟨rfl,r⟩
      · exact ⟨_,le_rfl,r⟩
      · exact ⟨_,le,r⟩
    obtain ⟨b,bt,s⟩ := aux
    left
    intro e he
    obtain ⟨j,hj⟩ := afford (e:=e) (d:=u+(x+m)-t) (by have a1 := pay (x+m) (by omega);rw [← add_assoc x] at he a1;omega)
    have fit : u+(x+m)-t ≤ e j := by omega
    obtain ⟨f,g,p,⟨z,b',hz,⟨w,ws,hw⟩,out⟩,eq⟩ :=
      s (spend e j (u+(x+m)-t)) (by rw [← add_assoc x,bill_next] at he; have := spent fit;omega)
    obtain ⟨i,hi⟩ := afford (e:=w) (d:=0) (by rw [mul_zero,ws]; omega)
    have one : 1 ≤ w i := hi
    refine ⟨_,z,p.step bt ok i j,hz,fun l => ?_⟩
    have wi : spend w i 1 l = 0 := Nat.eq_zero_of_le_zero
      ((single_le_sum (f:=spend w i 1) (fun _ _ => Nat.zero_le _) (mem_univ l)).trans
        (by have := spent one; omega))
    have r := refund fit l
    rw [eq,out,hw] at r
    have ew := refund one l
    rw [wi,zero_add] at ew
    rw [← ew] at r
    by_cases d : l=i <;> simp only [d,if_true,if_false,one_mul,zero_mul] at r ⊢ <;> omega

lemma stack6 {P : Pool k} {a : ℕ} (pos : 0 < N)
    (h : Serve6 u v s a x (withPackets P N t) (C+N*t))
    (le : t ≤ a) (ok : t ≤ s ∨ t = v ∨ t = u) (tu : t ≤ u)
    (pay : ∀ y ≥ x, k*(u+y-t)+(y+1)*t < seed u v s + bill u (y+1) + C + (x+N)*t) :
    Serve6 u v s t (x+N) P C :=
  (add6 h le ok tu pay).resolve_right fun q => (ne_of_gt pos) q.1


lemma start6 {P : Pool k} (hk : 1 ≤ k) (vu : v ≤ u) (hz : k*k ≤ C) (p0 : k*u ≤ C) (h : ready P C) :
    Serve6 u v s u 0 P C := by
  induction u, vu using Nat.le_induction with
  | base =>
    intro e he
    obtain ⟨f,g,p,r,eq⟩ := stars (n:=v-s) h (.inl hz) e (by simpa [seed,bill,edges] using he)
    exact ⟨f,g,.base (.ground p),r,eq⟩
  | succ u le ih =>
    have ih := ih (show k*u ≤ C from (Nat.mul_le_mul_left k (Nat.le_succ _)).trans p0)
    intro e he
    have next : seed (u+1) v s = seed u v s + u := by
      unfold seed
      rw [Nat.succ_sub le,bill_next,Nat.add_sub_of_le le,add_assoc]
    have b0 (a) : bill a 0 = 0 := by simp [bill,edges]
    have pay : k*u < ∑ i, e i := by
      rw [next,b0] at he
      rw [Nat.mul_succ] at p0
      omega
    obtain ⟨i,hi⟩ := afford pay
    have fit : u ≤ e i := by omega
    obtain ⟨f,g,p,r,eq⟩ := ih (spend e i u) (by rw [b0];rw [b0,next] at he;have := spent fit;omega)
    have base : Base v s u f := by cases p with | base p => exact p
    refine ⟨_,g,.base (base.grow i),r,?_⟩
    intro l
    have ex := refund fit l
    rw [eq] at ex
    omega

end Rainbow.Long
