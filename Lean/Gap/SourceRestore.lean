import Gap.SourceInsert

/-! Joining the two physical matrices restores the original problem.
Connectivity is tested separately for cuts that split the inserted
piece and cuts that are constant on it. -/
noncomputable section
namespace Gap.Source.Minimal
open Finset Slots Shore Blocks Replacement
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {p x : V} {S : Finset V}
    {M : Outer S → Outer S → ℕ} {b : Bool} {n : ↥S → ↥S → ℕ}

def join (G : SimpleGraph V) (M : Outer S → Outer S → ℕ) (n : ↥S → ↥S → ℕ) :=
  restore G S M + extend n

theorem join_deg (G : SimpleGraph V) (M : Outer S → Outer S → ℕ) (n : ↥S → ↥S → ℕ) (i : V) :
    deg (join G M n) i = deg (restore G S M) i + deg (extend n) i :=
  by simp [join,deg,sum_add_distrib]

variable (h : Minimal G p x S)
include h

theorem length_join (hm : Physical (graph G S) M) (n : ↥S → ↥S → ℕ) :
    length (join G M n) = length M + length n := by
  simp only [length,join_deg,Nat.cast_add,sum_add_distrib,total_extend]
  rw [h.total_lift hm];ring

theorem positive_cut (hm : Physical (graph G S) M) (hn : Physical (part G S) n)
    (A : Finset V) (ha : A.Nonempty) (ha' : A ≠ univ) : 0 < Gap.cut (join G M n) A := by
  have eq : Gap.cut (join G M n) A = Gap.cut (restore G S M) A + Gap.cut n (shore S A) := by
    rw [join,← cut_extend]
    simp [Gap.cut,sum_add_distrib]
  rw [eq]
  by_cases hi : (shore S A).Nonempty ∧ shore S A ≠ univ
  · exact Nat.add_pos_right _ (hn.conn _ hi.1 hi.2)
  let B := A.image (proj S)
  have he (i) : i ∈ A ↔ proj S i ∈ B := by
    refine ⟨mem_image_of_mem _,?_⟩
    intro he
    obtain ⟨j,hj,he⟩ := mem_image.mp he
    by_cases hs : i ∈ S
    · have hj' : j ∈ S := (proj_eq _ _).mp (he.trans ((proj_eq _ _).mpr hs))
      have hu : shore S A = univ := by
        by_contra hh
        exact hi ⟨⟨⟨j,hj'⟩,mem_shore.mpr hj⟩,hh⟩
      exact (mem_shore (i:=⟨i,hs⟩)).mp (hu.symm ▸ mem_univ _)
    exact ((same hs).mp he.symm).symm ▸ hj
  have hb : B ≠ univ := fun hu =>
    ha' (eq_univ_of_forall fun i => (he i).mpr (hu.symm ▸ mem_univ _))
  rw [h.cut_all A B he hm.symm hm.supp]
  exact Nat.add_pos_left (hm.conn _ (ha.image _) hb) _

theorem pattern (hm : Pattern (graph G S) (proj S p) (proj S x) b M)
    (hn : Physical (part G S) n) (ho : ∀ j, Odd (deg n j) ↔ Odd (load G S x b M j)) :
    Pattern G p x b (join G M n) := by
  refine ⟨⟨?_,?_,h.positive_cut hm.toPhysical hn⟩,?_⟩
  · intro i j
    simp only [join,Pi.add_apply,restore_symm hm.symm i j,extend]
    split_ifs <;> first | rfl | rw [hn.symm]
  · intro i j he
    simp only [join,Pi.add_apply,restore,ite_eq_right he,zero_add,extend]
    split_ifs <;> first | rfl | exact hn.supp _ _ he
  intro i
  rw [join_deg,deg_extend]
  split
  · next hi =>
      have hh := ho ⟨i,hi⟩
      have hp := ne_of_mem_of_not_mem hi h.away
      simp only [load,hp,false_or,Nat.odd_iff] at hh ⊢
      by_cases hx : i = x
      · cases b <;> simp [hx] at hh ⊢ <;> omega
      cases b <;> simp [hx,Ne.symm hx] at hh ⊢ <;> omega
  next hi =>
    rw [add_zero,h.lift_deg hi hm.supp,hm.odd,same hi,same hi]

end Gap.Source.Minimal
