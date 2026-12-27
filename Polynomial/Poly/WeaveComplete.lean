import Poly.WeaveBook

/-! # The terminal sweep and the residual graph controller

`batch_machine` computes the common law, projects the exterior dictionary,
runs the terminal routines, checks and selects physical witnesses, adds
the matrices, and forms parity masks, on all inputs.

`solve` needs a polynomial list of plans containing one priced plan on
each remaining block. The two- and three-terminal price lemmas use the
computed kernel witnesses. Other local sources can use `Weave.reduction`
directly, via `Supported.by_member` or `Supported.of_accounts`.
-/
namespace Poly.Weave
open Poly.Block Poly.Block.Matrix Poly.Repair Poly.Trim Poly.Layout GraphicTSP GraphicTSP.Input
open GraphicTSP.Search GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Gap Finset
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {t A : Rows} {s : List ℕ} {p : Common}
  {S : Finset (Fin n)} {base : Fin n} {h : Fin n → ℕ}
open Poly.Coupling Poly.Kernel

abbrev Plan := Payload Book
abbrev EPlan := EPayload EBook
abbrev Builder := Instance → List Plan

def batch (f : Builder) := outputs (allRows evaluate f)
variable {f : Builder} {a : Plan} {k : ℕ} {C : Cover G} {d : Trim.Record}

theorem batch_time (hf : ComputableInPolyTime f encInstance (encList EPlan)) :
    ComputableInPolyTime (batch f) encInstance encMasks :=
  outputs_time (allRows_time evaluate_time hf)

theorem batch_machine (hf : ComputableInPolyTime f encInstance (encList EPlan)) :
    RunsInPolyTime encInstance encMasks (batch f) :=
  runsInPolyTime_of_computableInPolyTime (batch_time hf)

noncomputable def common (a : Plan) (i : Idx (Outer.joint a.1.1)) :=
  read a.1.2 ((Outer.joint a.1.1).cells.get i).value

def Certified (C : Cover G) (a : Plan) : Prop :=
  a.2.1 = n ∧ Priced C a.2.2 (common a) (weight (Outer.joint a.1.1))

theorem Certified.supported (h : Certified C a) (ha : a ∈ f (graphInput G,d)) :
    Supported C (allRows evaluate f (graphInput G,d)) := by
  apply h.2.supported
  intro i
  have he : line n a.2.2 (common a i) = sample evaluate a i := by rw [← h.1];rfl
  rw [he]
  exact appears ha i

def Sufficient (k : ℕ) (f : Builder) : Prop :=
  ∀ {n : ℕ} {G : SimpleGraph (Fin n)}, TwoConnected G → 4 ≤ n →
    ¬ Residual.Covered k G → PackingMasks.test (graphInput G) = false →
    let d := Trim.coverData (graphInput G)
    ∀ C : Cover G, Trim.Recorded d C → ∃ a ∈ f (graphInput G,d), Certified C a

theorem solve (hf : ComputableInPolyTime f encInstance (encList EPlan))
    (h : Sufficient k f) : Solves (Residual.solve k (Residual.addRings (batch f))) := by
  apply sweep_solve evaluate_time hf
  intro n G hg hn hu ht d C hd
  obtain ⟨a,ha,hc⟩ := h hg hn hu ht C hd
  exact hc.supported ha

end Poly.Weave
