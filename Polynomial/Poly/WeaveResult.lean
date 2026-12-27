import Poly.WeaveTime
import Poly.WeaveAssembly

/-! # From polynomially generated offers to the arbitrary-graph controller -/
namespace Poly.Weave
open Poly.Block Poly.Block.Matrix Poly.Repair Poly.Trim Poly.Layout GraphicTSP GraphicTSP.Input
open GraphicTSP.Search GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Gap Finset
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {t A : Rows} {s : List ℕ} {p : Common}
  {S : Finset (Fin n)} {base : Fin n} {h : Fin n → ℕ}

abbrev Make := Instance → List Row

def outputs (f : Make) : Generator := fun x => (f x).map (emit x.1)

variable {f : Make} {k : ℕ}

theorem outputs_time (hf : ComputableInPolyTime f encInstance (encList ERow)) :
    ComputableInPolyTime (outputs f) encInstance encMasks := by
  have hg := (fst encInstance ERow).fst'
  have he := emit_time.comp (hg.prod (snd encInstance ERow))
  exact mapWithInput (f:=fun x : Instance => emit x.1) hf he

theorem outputs_machine (hf : ComputableInPolyTime f encInstance (encList ERow)) :
    RunsInPolyTime encInstance encMasks (outputs f) :=
  runsInPolyTime_of_computableInPolyTime (outputs_time hf)

def Provides (k : ℕ) (f : Make) : Prop :=
  ∀ {n : ℕ} {G : SimpleGraph (Fin n)}, TwoConnected G → 4 ≤ n →
    ¬ Residual.Covered k G → PackingMasks.test (graphInput G) = false →
    let d := Trim.coverData (graphInput G)
    ∀ C : Cover G, Trim.Recorded d C → Supported C (f (graphInput G,d))

theorem reduction (hf : ComputableInPolyTime f encInstance (encList ERow))
    (h : Provides k f) :
    Solves (Residual.solve k (Residual.addRings (outputs f))) := by
  apply Result.complete (outputs_time hf)
  intro n G hg hn hu ht d C hd
  exact (h hg hn hu ht C hd).bounds

end Poly.Weave
