import Gap.SourceThreeLabels

/-! A universal gate rule may also serve as the designated member's
rule. In that case the common law even has all the old marginals. -/
noncomputable section
namespace Gap.Source
open Finset Labelled Accounts Missing
open scoped Classical
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : SimpleGraph V} {a b : E → V} {S : Finset V} {rank : V → ℕ} {c d : ℝ}

theorem Shared.mono (h : Shared G a b S rank c) (hc : c ≤ d) :
    Shared G a b S rank d := by
  intro P hP
  obtain ⟨I,f,w,B,m,hw,he,hm,hc'⟩ := h P hP
  exact ⟨I,f,w,B,m,hw,he,hm,hc'.trans hc⟩

theorem Shared.of_gate (hl : ∀ e, a e ≠ b e) (hb : noBridge a b)
    (h : GateCan G a b S ∅ rank c) : Shared G a b S rank c := by
  obtain ⟨Q,hQ,price⟩ := h
  intro P hP
  let U (v) := if v ∈ S then Q v else P v
  have hu : Bundle U a b := by
    intro v
    unfold U
    split
    · exact hQ _
    exact hP _
  obtain ⟨I,f,w,B,hw,hit,flag⟩ := bundles U a b hl hu hb
  have he (T : Finset V) (R : V → Finset E) (hr : ∀ v ∈ T, U v = R v) :
      Equipped R T w B := by
    constructor
    · intro i v hv
      rw [← hr v hv]
      exact hit i v
    intro v hv
    rw [← hr v hv]
    exact flag v
  obtain ⟨m,hm,hc⟩ := price w B (hw.restrict S) (he S Q fun v hv => ite_eq_left hv)
  exact ⟨I,f,w,B,m,⟨hw.pos,hw.prob,hw.even,fun e _ => hw.marginal e⟩,
    he Sᶜ P (fun v hv => ite_eq_right (mem_compl.mp hv)),hm,hc⟩

end Gap.Source
