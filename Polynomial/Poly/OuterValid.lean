import Poly.OuterJoint
import Gap.SourceSharedLaw

/-! # Positive support and simultaneous active-site requirements -/
namespace Poly.Outer
open GraphicTSP Finset Poly.Coupling Poly.Coupling.Stack Poly.Coupling.Stack.Bits
open Gap.Labelled Poly.Kernel
variable {V F : Type} [DecidableEq V] [Fintype F]
    {a b : F → V} {G : MGraph} {p : Law Bits.Vector}
    {d : Encoding a b G} {P : V → Finset F}

namespace Bundled

theorem positive (h : Bundled d P p) (i : Idx p) : 0 < weight p i := by
  have hi := h.bitLaw.valid.positive _ (p.cells.get_mem i)
  have hd := h.bitLaw.valid.den_pos
  unfold weight
  positivity

theorem valid (h : Bundled d P p) (i : Idx p) : Gap.Source.Valid a b (d.row p i) :=
  fun v => ⟨h.accounts.even i v,h.accounts.saturated i (h.positive i) v⟩

theorem selected (h : Bundled d P p) {T : Finset V} {M : V → F → Bool}
    (hm : ∀ v ∈ T, P v = (inc a b v).filter (fun e => M v e))
    (hc : ∀ v ∈ T, (P v).card = 2) (i : Idx p) :
    Gap.Source.Good a b T M (d.row p i) := by
  intro v
  refine ⟨(h.valid i v).1,fun _ => (h.valid i v).2,?_⟩
  intro hv
  obtain ⟨e,he,h'⟩ := h.hits i v (hc v hv)
  rw [hm v hv] at he
  exact ⟨e,(mem_filter.mp he).1,(mem_filter.mp he).2,h'⟩

theorem legal [DecidableEq F] (h : Bundled d P p) (hl : Gap.Missing.Legal P a b)
    (S : Finset V) : Gap.Accounts.Hit P S (d.row p) :=
  fun i v _ hv => h.hits i v (hl v hv).1

end Bundled

theorem real_event (g : Bits.Vector → Bool) :
    (∑ i : Idx p, if g (p.cells.get i).value then weight p i else 0) =
      (p.prob g true : ℝ) := by
  rw [Law.prob]
  push_cast
  rw [← real_score]
  refine sum_congr rfl ?_
  intro i _
  simp [indicator,mul_ite]

end Poly.Outer
