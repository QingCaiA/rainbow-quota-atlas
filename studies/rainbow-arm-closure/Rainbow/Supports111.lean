import Rainbow.Rays111

/-! Passing a full branch along a forest does not require a second
full-length arm. The other positive arm ensures the endpoint is a hub. -/
open Finset
namespace Rainbow.ArmClosure
open PruneRank Spectrum Profile
variable {P : Profile} {G : ℕ → ℕ → Prop} {a i v u r d j : ℕ} {D E : Finset ℕ}

def LongAt (P : Profile) (r i : ℕ) := ∃ a < P.m, P.parent a = i ∧ r ≤ P.len a

def ForkAt (G : ℕ → ℕ → Prop) (E : Finset ℕ) (i : ℕ) :=
  ∃ y ∈ E, ∃ z ∈ E, y ≠ z ∧ G i y ∧ G i z

def Ends (P : Profile) (G : ℕ → ℕ → Prop) (r : ℕ) (E : Finset ℕ) :=
  ∀ i ∈ E, P.Twin 1 i ∧ (LongAt P r i ∨ ForkAt G E i)

lemma jointHub (ha : a < P.m) (lo : 1 ≤ j) (hi : j < P.len a) :
    Hub P.vertices (P.Edge G) (P.atArm a (2*j)) :=
  (joint lo hi).lift (P.atArm a)
    (fun _ _ _ _ eq => by simpa only [second] using congrArg Prod.snd eq)
    (fun _ hx => arm_in ha (Nat.le_of_lt_succ (mem_range.mp hx)))
    (fun _ _ _ _ => edge_arm ha)

lemma alongArm (ha : a < P.m) (lo : 1 ≤ j) (hi : j+d < P.len a) :
    Ray P.vertices (P.Edge G) (P.atArm a (2*(j-1))) (P.atArm a (2*j)) d := by
  induction d generalizing j with
  | zero => exact .stop (jointHub ha lo hi)
  | succ d ih =>
    refine .climb (jointHub ha lo (by omega)) ?_
      (armTriangle (x:=2*j) (y:=2*(j+1)) (z:=2*j+1) ha (j:=j) (by omega)
        (by omega) (by omega)) ?_
    · intro e
      have h := congrArg Prod.snd e
      simp only [second] at h
      omega
    simpa only [Nat.add_sub_cancel] using ih (j:=j+1) (by omega) (by omega)

lemma outward (ha : a < P.m) (pa : P.parent a = i) (hi : d+1 < P.len a) :
    Ray P.vertices (P.Edge G) (base i) (a,2) d := by
  simpa [atArm,pa] using alongArm (G:=G) ha (j:=1) (d:=d) le_rfl (by omega)

lemma fromArm (one : P.Twin 1 i) (long : LongAt P (d+1) i) (v : ℕ) :
    Ray P.vertices (P.Edge G) (base v) (base i) d := by
  cases d with
  | zero => exact .stop (one.hub le_rfl)
  | succ d =>
    obtain ⟨a,ha,pa,hi⟩ := long
    exact .climb (one.hub le_rfl) (by simp [base]) (firstTriangle ha pa (by omega))
      (outward ha pa (by omega))

def Offers (P : Profile) (G : ℕ → ℕ → Prop) (d : ℕ) (E : Finset ℕ) (i : ℕ) :=
  ∀ v ∈ E, G v i → Ray P.vertices (P.Edge G) (base v) (base i) d

lemma other (h : ForkAt G E i) (v) : ∃ j ∈ E, v ≠ j ∧ G i j := by
  obtain ⟨y,hy,z,hz,ne,e,g⟩ := h
  by_cases k : v=y
  · exact ⟨z,hz,k ▸ ne,g⟩
  exact ⟨y,hy,k,e⟩

set_option maxHeartbeats 900000 in
theorem relay
    (sub : E ⊆ range P.q) (tree : Forest E G)
    (h : ∀ i ∈ E, P.Twin 1 i ∧ (Offers P G d E i ∨ ForkAt G E i)) :
    ∀ i ∈ E, Offers P G d E i := by
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    rcases E.eq_empty_or_nonempty with rfl|ne
    · simp
    obtain ⟨x,hx,one⟩ := tree _ Subset.rfl ne
    let T := E.erase x
    have incl : T ⊆ E := erase_subset ..
    have fromX : Offers P G d E x := by
      refine (h x hx).2.resolve_right ?_
      rintro ⟨y,hy,z,hz,ny,e,g⟩
      exact ny (one _ hy _ hz e g)
    have pass (i) (hi : i ∈ E) (v j) (hj : j ∈ E) (vj : v ≠ j) (e : G i j)
        (out : Ray P.vertices (P.Edge G) (base i) (base j) d) :
        Ray P.vertices (P.Edge G) (base v) (base i) d :=
      .pass (y:=base j) ((h _ hi).1.hub le_rfl) (fun m => vj (congrArg Prod.fst m))
        (edge_base (mem_range.mp (sub hi)) (mem_range.mp (sub hj)) e) out
    have keep (i) (hi : i ∈ T) : P.Twin 1 i ∧ (Offers P G d T i ∨ ForkAt G T i) := by
      refine ⟨(h _ (incl hi)).1,?_⟩
      by_cases adj : G i x
      · exact .inl fun v hv _ => pass i (incl hi) v x hx (mem_erase.mp hv).1 adj
          (fromX _ (incl hi) adj)
      rcases (h _ (incl hi)).2 with o|⟨y,hy,z,hz,m,e,g⟩
      · exact .inl fun v hv => o _ (incl hv)
      exact .inr ⟨y,mem_erase.mpr ⟨fun p => adj (p ▸ e),hy⟩,
        z,mem_erase.mpr ⟨fun p => adj (p ▸ g),hz⟩,m,e,g⟩
    have smaller := ih T (erase_ssubset hx) (incl.trans sub)
      (fun A ha => tree A (ha.trans incl)) keep
    intro i hi v hv e
    by_cases ix : i=x
    · subst i
      exact fromX _ hv e
    have it : i ∈ T := mem_erase.mpr ⟨ix,hi⟩
    by_cases vx : v=x
    · subst v
      rcases (h i hi).2 with start|fork
      · exact start _ hx e
      obtain ⟨j,hj,m,g⟩ := other fork x
      exact pass i hi x j hj m g (smaller j (mem_erase.mpr ⟨m.symm,hj⟩) i it g)
    exact smaller _ it _ (mem_erase.mpr ⟨vx,hv⟩) e

theorem carried (hr : 1 ≤ r) (s : ∀ i j, G i j → G j i) (_l : ∀ i, ¬G i i)
    (sub : E ⊆ range P.q) (tree : Forest E G) (ends : Ends P G r E) :
    ∀ i ∈ E, ∀ v ∈ E, G i v → Guard P.vertices (P.Edge G) (r-1) (base i) (base v) := by
  have o : ∀ i ∈ E, Offers P G (r-1) E i := by
    apply relay sub tree
    intro i hi
    obtain ⟨one,a⟩ := ends _ hi
    refine ⟨one,a.imp_left ?_⟩
    intro long v _ _
    exact fromArm one (by rwa [Nat.sub_add_cancel hr]) v
  intro i hi v hv e
  have bi := mem_range.mp (sub hi)
  have bv := mem_range.mp (sub hv)
  exact ⟨edge_base bi bv e,edge_base bv bi (s _ _ e),o _ hi _ hv (s _ _ e),o _ hv _ hi e⟩

theorem twoEdges (hr : 1 ≤ r) (s : ∀ i j, G i j → G j i) (_l : ∀ i, ¬G i i)
    (sub : E ⊆ range P.q) (tree : Forest E G) (ends : Ends P G r E) (many : ¬FewEdges E G) :
    Obstruction P.vertices (P.Edge G) (r-1) True := by
  have guard := carried hr s _l sub tree ends
  by_contra miss
  apply many
  intro i hi j hj e u hu v hv g
  by_contra ne
  exact miss ⟨_,_,_,_,guard _ hi _ hj e,guard _ hu _ hv g,.inl trivial,.inl trivial,by
    simpa only [base,Prod.mk.injEq,and_true] using ne⟩

end Rainbow.ArmClosure
