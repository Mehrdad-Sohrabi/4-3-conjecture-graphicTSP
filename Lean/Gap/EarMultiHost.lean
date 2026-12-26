import Gap.EarMultiNetwork

/-! # Contraction preserves a second crossing as a physical label -/
noncomputable section
namespace Gap.Cover
open Finset Ear Links Labelled Contraction
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (C : Cover G)

def Twins (i j : C.Piece) : Prop :=
  ∀ e, C.exterior.joins e i j → ∃ d, C.exterior.joins d i j ∧ d ≠ e

theorem redundant (hg : Bridgeless G) :
    Links.Redundant (Contraction.graph C.packing G) C.Twins := by
  intro S i j hi hj hij hpar
  unfold Twins at hpar
  push Not at hpar
  obtain ⟨e,he,hu⟩ := hpar
  have hb : noBridge C.exterior.a C.exterior.b := Contraction.bridgeless C.packing hg
  have h' : ∃ d, d ≠ e ∧ (C.exterior.a d ∈ S ↔ C.exterior.b d ∉ S) := by
    rcases he with ⟨ha,hb'⟩|⟨ha,hb'⟩
    · exact hb S e (ha.symm ▸ hi) (hb'.symm ▸ hj)
    obtain ⟨d,hd,hh⟩ := hb Sᶜ e (by simpa [ha] using hj) (by simpa [hb'] using hi)
    exact ⟨d,hd,by simp at hh; tauto⟩
  obtain ⟨d,hd,hh⟩ := h'
  have hadj : (Contraction.graph C.packing G).Adj (C.exterior.a d) (C.exterior.b d) :=
    collapse _ d.property.1 (loopless d)
  by_cases ha : C.exterior.a d ∈ S
  · refine ⟨_,ha,_,hh.mp ha,hadj,?_⟩
    by_contra! h
    exact hd (hu _ (.inl h))
  refine ⟨_,by_contra (fun h => ha (hh.mpr h)),_,ha,hadj.symm,?_⟩
  by_contra! h
  exact hd (hu _ (.inr h.symm))

end Gap.Cover
