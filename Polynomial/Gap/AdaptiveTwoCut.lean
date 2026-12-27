import Gap.AdaptiveStretchPrice

/-! # The strict two-terminal inequality through two-edge cuts -/
noncomputable section
namespace Gap.Adaptive
open Finset GraphicTSP GraphicTSP.Matching Obstruction Peripheral Flexible Labelled Terminal Policy
open scoped Classical
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {G : SimpleGraph V}
    {J : MGraph} {b : J.Edge} {φ : E → J.Edge} {z c : ℕ} {s t : V}
    (N : Network G J (· ≠ b) φ) {U : Finset ℕ}

namespace Network

theorem of_policy (h : Regular J) (hb : Joins b z c) (hs : N.base s = some z)
    (ht : N.base t = some c) (hP : Policy.Feasible b True) :
    ∃ a o, Tour G a ∧ OpenTour G s t o ∧
      length a + 2 * length o ≤ 4 * (Fintype.card V : ℝ) - 6 := by
  obtain ⟨I,inst,p,B,D,hl,hr,_,hstrict⟩ := hP
  let M := fun i => realise N (B i) (D i)
  obtain ⟨a,o,ha,ho,hle⟩ := best_states p (fun i => B i b) (fun i => length (M i))
    hl.nonneg hl.total (hl.marginals b)
  have cost := Policy.expected N h hb hs ht hl hr
  have save := hstrict trivial
  have hlt : length (M a) + 2 * length (M o) < 4 * (Fintype.card V : ℝ) - 5 := by
    unfold M at hle ⊢
    linarith
  refine ⟨M a,M o,(Policy.realize N h hb hs ht (hl.perfect a) (hr a)).1 ha,
    (Policy.realize N h hb hs ht (hl.perfect o) (hr o)).2 ho,?_⟩
  have hh (i) : length (M i) = (↑(∑ e, mult N (B i) (D i) e) : ℝ) := by
    unfold M realise;rw [matrix_length,Nat.cast_sum]

  rw [hh a,hh o] at hlt ⊢
  let m := (∑ e, mult N (B a) (D a) e) + 2 * ∑ e, mult N (B o) (D o) e
  have hi := integer_saving (m := m) (n := Fintype.card V)
    (by unfold m;simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat];exact hlt)
  unfold m at hi
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hi
  exact hi

/-- Section 8, last case of equation (3). -/
theorem two_terminal_two_cut (h : Valid b) (hb : Joins b z c) (hs : N.base s = some z)
    (ht : N.base t = some c) (hm : Minimal b U) (hsize : 4 ≤ U.card) :
    ∃ a o, Tour G a ∧ OpenTour G s t o ∧
      length a + 2 * length o ≤ 4 * (Fintype.card V : ℝ) - 6 :=
  N.of_policy h.toRegular hb hs ht (minimal h hm (by omega))

/-- Section 9.1 with the weaker hypothesis that some three vertices
of the completed kernel are never separated by a two-edge cut. -/
theorem two_terminal_robust (h : Valid b) (hb : Joins b z c) (hs : N.base s = some z)
    (ht : N.base t = some c) (hr : Strong J) :
    ∃ a o, Tour G a ∧ OpenTour G s t o ∧
      length a + 2 * length o ≤ 4 * (Fintype.card V : ℝ) - 6 :=
  N.of_policy h.toRegular hb hs ht (robust h hr)

end Network
end Gap.Adaptive
