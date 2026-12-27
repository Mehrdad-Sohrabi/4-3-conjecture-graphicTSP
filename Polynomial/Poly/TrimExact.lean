import Poly.TrimDefect

/-! The graph input determines every field of the produced cover. In
particular, the existential quantifier in the output specification does
not allow a postprocessing choice among different combinatorial covers. -/
namespace Poly.Trim
open Gap GraphicTSP

variable {n : ℕ} {G : SimpleGraph (Fin n)} {C D : Cover G} {p : Output}

theorem Codes.unique {A : Rows} {U V : SimpleGraph (Fin n)}
    (hu : Codes A U) (hv : Codes A V) : U = V := by
  ext i j
  exact (hu.2 i j).symm.trans (hv.2 i j)

theorem Encodes.unique (h : Encodes p C) (h' : Encodes p D) : C = D := by
  have hu := h.1.unique h'.1
  have hf := h.2.1.unique h'.2.1
  have hp := h.2.2.1.trans h'.2.2.1.symm
  have hm := h.2.2.2.trans h'.2.2.2.symm
  cases C
  cases D
  cases hu
  cases hf
  cases hp
  cases hm
  rfl

theorem exact_cover :
    RunsInPolyTime encGraphInput ERecord coverData ∧
    ∀ {n : ℕ} {G : SimpleGraph (Fin n)}, TwoConnected G → 4 ≤ n →
      let result := coverData (graphInput G)
      (∃! C : Cover G, Recorded result C) ∧
        (result.2.1 : ℝ) ≤ 2 * (LP G - n) := by
  refine ⟨data_machine.1,?_⟩
  intro n G hg hn
  obtain ⟨C,hc,hb⟩ := data_machine.2 hg hn
  exact ⟨⟨C,hc,fun D hd => hd.1.unique hc.1⟩,hc.2.1 ▸ hb⟩

end Poly.Trim
