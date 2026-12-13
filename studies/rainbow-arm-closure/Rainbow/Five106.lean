import Rainbow.Join106
import Rainbow.Network106

open Finset
namespace Rainbow.Crossing
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {c : V → V → C} {S T U : Finset V} {B F : Finset C}
  {E : Finset (V × V)} {d b A h N m : ℕ} {v w : V}

def Five (c : V → V → C) (S : Finset V) (m : ℕ) (v w : V) :=
  ∀ U : Finset V, ∀ F : Finset C, U.card ≤ m → F.card ≤ m → v ∉ U → w ∉ U →
    ∃ g, Trail c (S \ U) F g 5 ∧ g 0=v ∧ g 5=w

set_option maxHeartbeats 1300000 in
theorem Sample.five (s : Sample c S T B E b A d N h)
    (space : m+4 ≤ h) (vs : v ∈ S) (ws : w ∈ S) (ne : v ≠ w)
    (a : Ready c E N h v) (r : Ready c E N h w) : Five c S m v w := by
  intro U F u f vu wu
  obtain ⟨⟨i,x⟩,e,⟨j,y⟩,z,l,t,g⟩ := s.choose (U:=U) (F:=F) a r (by omega) (by omega)
  obtain ⟨is',xs,ix,_⟩ := mem_pairs.mp (s.pts e)
  obtain ⟨js,ys,jy,_⟩ := mem_pairs.mp (s.pts z)
  simp only [Leg,Compatible,mem_insert,not_or] at l t g
  obtain ⟨⟨_,iw,iu⟩,⟨_,xw,xu⟩,vi,vx,ci,ic,eq,_⟩ := l
  obtain ⟨⟨ji,jx,jv,_,ju⟩,⟨yi,_,yv,_,yu⟩,wj,wy,⟨d1,d2,d3⟩,⟨e1,e2,e3⟩,d4,_⟩ := t
  obtain ⟨xy,hf,h1,h2,h3,h4⟩ := g
  have wm := mem_sdiff.mpr (show w ∈ S ∧ w ∉ U from ⟨ws,wu⟩)
  have jm := mem_sdiff.mpr (show j ∈ S ∧ j ∉ U from ⟨js,ju⟩)
  have ym := mem_sdiff.mpr (show y ∈ S ∧ y ∉ U from ⟨ys,yu⟩)
  obtain ⟨k,p,k0,k2,inks,pts⟩ := seed (mem_sdiff.mpr ⟨vs,vu⟩) (mem_sdiff.mpr ⟨is',iu⟩) vi ci
    (mem_sdiff.mpr ⟨xs,xu⟩) vx ix ic eq.symm
  have step := p.step ym (by rw [pts];simp [Ne.symm xy,yi,yv])
    (by rwa [k2]) (by rw [inks,k2];simp [h1,h2])
  have step' := step.step jm
    (by rw [verts_snoc,pts];simp [jy,jx,ji,jv])
    (by rw [snoc_last,s.cap.sym y j];exact e3)
    (by rw [snoc_last,links_snoc,inks,k2,s.cap.sym y j];simp [Ne.symm h4,e1,e2])
  have last := step'.step wm
    (by rw [verts_snoc,verts_snoc,pts];simp [wj,wy,Ne.symm xw,Ne.symm iw,Ne.symm ne])
    (by rw [snoc_last,s.cap.sym j w];exact d3)
    (by rw [snoc_last,links_snoc,links_snoc,inks,k2,snoc_last,s.cap.sym j w,s.cap.sym y j]
        simp [d4,Ne.symm h3,d1,d2])
  refine ⟨_,last,?_,snoc_last ..⟩
  rwa [snoc_old _ _ (Nat.zero_le _),snoc_old _ _ (Nat.zero_le _),snoc_old _ _ (Nat.zero_le _)]

end Rainbow.Crossing
