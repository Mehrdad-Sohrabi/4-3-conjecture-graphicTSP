import Gap.CircleAttach
import Gap.Assembly

/-!
# Physical circle contributions in a larger host

An injection maps positions to the vertices of the host. Costs and parity
transfer under this map. A positive edge cut or a usable exit on every
nonempty shore yields the required route in the assembly of Section 13.
-/

noncomputable section
namespace Gap.Circle

open Finset Labelled Assembly
variable {q : ℕ} {V K : Type} [Fintype V] [DecidableEq V]
variable (site : Fin q ↪ V) (m : Fin q → ℕ)

def body : Piece V := matrix site (fun e => site (finRotate q e)) m

omit [Fintype V] in
theorem body_symm (i j : V) : body site m i j = body site m j i :=
  matrix_symm _ _ _ i j

omit [Fintype V] in
theorem body_host {G : SimpleGraph V} (ha : ∀ e, G.Adj (site e) (site (finRotate q e)))
    (i j : V) (hij : ¬G.Adj i j) : body site m i j = 0 := by
  unfold body matrix
  apply sum_eq_zero
  intro e _
  have h₁ := ha e
  have h₂ := h₁.symm
  split_ifs <;> grind

omit [Fintype V] in
theorem body_inside (i j : Fin q) :
    body site m (site i) (site j) = physical m i j := by
  simp only [body,physical,matrix,site.injective.eq_iff,id_eq]

theorem body_length : length (body site m) = length (physical m) := by
  rw [body,physical,matrix_length,matrix_length]

theorem body_deg (hq : 2 ≤ q) (i : Fin q) :
    deg (body site m) (site i) = deg (physical m) i := by
  rw [body,physical,matrix_degree _ _ m (fun e => site.injective.ne (loopless hq e)),
    matrix_degree id (finRotate q) m (loopless hq)]
  simp only [inc,site.injective.eq_iff,id_eq]

theorem body_outside (hq : 2 ≤ q) (i : V) (hi : i ∉ Set.range site) :
    deg (body site m) i = 0 := by
  rw [body,matrix_degree _ _ m (fun e => site.injective.ne (loopless hq e))]
  have hempty : inc site (fun e => site (finRotate q e)) i = ∅ := by
    refine eq_empty_of_forall_notMem ?_
    intro e he
    rcases (mem_filter.mp he).2 with h|h
    · exact hi ⟨e,h⟩
    · exact hi ⟨_,h⟩
  rw [hempty,sum_empty]

theorem body_parity (hq : 2 ≤ q) {B : Fin q → Bool} (hb : Matches B m)
    (external : V → ℕ)
    (hin : ∀ i, Even (((inc id (finRotate q) i).filter fun e => B e).card + external (site i)))
    (hout : ∀ v ∉ Set.range site, Even (external v)) :
    ∀ v, Even (deg (body site m) v + external v) := by
  intro v
  by_cases hv : v ∈ Set.range site
  · obtain ⟨i,rfl⟩ := hv
    have h := hin i
    rw [body_deg site m hq,Nat.even_iff,Nat.add_mod,hb i]
    rwa [Nat.even_iff,Nat.add_mod] at h
  · rw [body_outside site m hq v hv,zero_add]
    exact hout v hv

variable {M : K → Piece V} {k : K}

omit [Fintype V] in
theorem route_to_exit (hk : M k = body site m) (A : Fin q → Prop)
    (hexit : ∀ S : Finset (Fin q), S.Nonempty →
      0 < cut (physical m) S ∨ ∃ v ∈ S, A v) (i : Fin q) :
    ∃ j, A j ∧ Route M (site i) (site j) := by
  classical
  let S := univ.filter fun j => Route M (site i) (site j)
  have hS : S.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,Route.start _⟩⟩
  rcases hexit S hS with hcut|⟨j,hj,ha⟩
  · have hz : cut (physical m) S = 0 := by
      apply sum_eq_zero
      intro u hu
      apply sum_eq_zero
      intro v hv
      by_contra hn
      have hpos : 0 < M k (site u) (site v) := by
        rw [hk,body_inside]
        exact Nat.pos_of_ne_zero hn
      exact mem_compl.mp hv (mem_filter.mpr ⟨mem_univ _,
        Route.step (mem_filter.mp hu).2 k hpos⟩)
    exact (hcut.ne' hz).elim
  · exact ⟨j,ha,(mem_filter.mp hj).2⟩

omit [Fintype V] in
theorem route_inside (hk : M k = body site m) (hc : Connected m) (i j : Fin q) :
    Route M (site i) (site j) := by
  obtain ⟨u,hu,hr⟩ := route_to_exit site m hk (fun u => u = j) (by
    intro S hS
    by_cases h : S = univ
    · exact Or.inr ⟨j,by simp [h],rfl⟩
    exact Or.inl (hc S hS h)) i
  exact hu ▸ hr

omit [Fintype V] in
/-- The two internal components, when there are two, need only reach
one of the two exits. Used exits have actual edges into earlier pieces. -/
theorem descending [NeZero q] (hk : M k = body site m) {a : Fin q} {h r : Bool}
    (hr : Reaches a m h r) (rank : V → ℕ) (i : Fin q)
    (h0 : 0 < firstExit h r →
      ∃ (l : K) (w : V), 0 < M l (site 0) w ∧ rank w < rank (site i))
    (ha : 0 < r.toNat →
      ∃ (l : K) (w : V), 0 < M l (site a) w ∧ rank w < rank (site i)) :
    ∃ w, rank w < rank (site i) ∧ Route M (site i) w := by
  let A := fun j => (j = 0 ∧ 0 < firstExit h r) ∨ (j = a ∧ 0 < r.toNat)
  obtain ⟨j,hj,hrj⟩ := route_to_exit site m hk A (by
    intro S hS
    rcases hr S hS with h|⟨hz,h₁⟩|⟨hb,h₂⟩
    · exact Or.inl h
    · exact Or.inr ⟨0,hz,Or.inl ⟨rfl,h₁⟩⟩
    · exact Or.inr ⟨a,hb,Or.inr ⟨rfl,h₂⟩⟩) i
  rcases hj with ⟨rfl,h₁⟩|⟨rfl,h₂⟩
  · obtain ⟨l,w,he,hl⟩ := h0 h₁
    exact ⟨w,hl,Route.step hrj l he⟩
  · obtain ⟨l,w,he,hl⟩ := ha h₂
    exact ⟨w,hl,Route.step hrj l he⟩

end Gap.Circle
