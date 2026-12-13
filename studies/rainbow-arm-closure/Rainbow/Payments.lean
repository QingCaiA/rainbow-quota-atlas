import Rainbow.Reserve
open Finset
namespace Rainbow.Nested
open Cuts
variable {k x u v t m N C r : ℕ}

/-- A row splits into a packet to the current prefix of the hub and one
monochromatic remainder. The admissible prefixes can only shrink. -/
inductive Rows {k : ℕ} (u v : ℕ) : ℕ → ℕ → Money k → Prop
  | base {f} (p : Plan (u-v) f) : Rows u v u 0 f
  | step {a t x f} (old : Rows u v a x f) (le : t ≤ a) (ok : t ≤ v ∨ t = u)
      (i j : Fin k) : Rows u v t (x+1) (fun l =>
        f l + (if l=i then t else 0) + (if l=j then u+x-t else 0))

noncomputable def bill (u x : ℕ) := edges x + x*u
lemma bill_next (u x : ℕ) : bill u (x+1) = bill u x + (u+x) := by
  unfold bill
  rw [stepEdges,Nat.succ_mul]
  omega

def Serve (u v t x : ℕ) (P : Pool k) (C : ℕ) : Prop :=
  ∀ e : Money k, (∑ i, e i) = edges (u-v) + bill u x + C →
    ∃ f g, Rows u v t x f ∧ P g ∧ ∀ i, e i = f i + g i

lemma units (N : ℕ) : ready (packets (k:=k) N 1) (N*1) := by
  intro e he
  exact ⟨e,by simpa using he,by simp⟩

lemma addRows {P : Pool k} {a : ℕ}
    (h : Serve u v a x (withPackets P m t) (C+m*t))
    (le : t ≤ a) (ok : t ≤ v ∨ t = u) (tu : t ≤ u)
    (pay : ∀ y ≥ x, k*(u+y-t)+(y+1)*t < edges (u-v) + bill u (y+1) + C + (x+m)*t) :
    Serve u v t (x+m) P C ∨ (m = 0 ∧ Serve u v a x P C) := by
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
    have hh : Serve u v a x (withPackets Q m t) (C+t+m*t) := by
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
    have aux : ∃ b, t ≤ b ∧ Serve u v b (x+m) Q (C+t) := by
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

lemma stack {P : Pool k} {a : ℕ} (pos : 0 < N)
    (h : Serve u v a x (withPackets P N t) (C+N*t))
    (le : t ≤ a) (ok : t ≤ v ∨ t = u) (tu : t ≤ u)
    (pay : ∀ y ≥ x, k*(u+y-t)+(y+1)*t < edges (u-v) + bill u (y+1) + C + (x+N)*t) :
    Serve u v t (x+N) P C :=
  (addRows h le ok tu pay).resolve_right fun q => (ne_of_gt pos) q.1

lemma core {P : Pool k} (hz : k*k ≤ C) (h : ready P C) :
    Serve u v u 0 P C := by
  intro e he
  obtain ⟨f,g,p,r,eq⟩ := stars (n:=u-v) h (.inl hz) e (by simpa [bill,edges] using he)
  exact ⟨f,g,.base p,r,eq⟩

lemma safe {y : ℕ} (hk : 1 ≤ k) (h : k*k ≤ x*u) :
    k*(u+y-u)+(y+1)*u < edges (u-v) + bill u (y+1) + C + (0+x)*u := by
  rw [Nat.add_sub_cancel_left,zero_add]
  unfold bill
  have aux : 2*k*y ≤ k*k + y*y := by
    have s : 2*(k:ℤ)*y ≤ (k:ℤ)*k + (y:ℤ)*y := by nlinarith [sq_nonneg ((k:ℤ)-y)]
    exact_mod_cast s
  linarith only [aux,twice (y+1),h,Nat.zero_le (edges (u-v)),Nat.zero_le C,
    Nat.mul_pos hk hk,Nat.zero_le y]
end Rainbow.Nested
