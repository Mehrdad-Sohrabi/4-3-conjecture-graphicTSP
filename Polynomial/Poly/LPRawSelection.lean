import Poly.LPRawFlow
import Poly.LPRawTable
import Poly.LPRawTrials
import Poly.LPRawTime

/-! A single machine on graph inputs. All LP rows, column numbers, guards,
objective vectors and adaptive threshold batches are constructed from the
decoded graph. Entries are tested in row-major order, including nonedges,
so the order is independent of the sparsity pattern of the input. -/
namespace Poly.Face.Raw
open GraphicTSP GraphicTSP.Input Cslib.Complexity Controller Gap Turing.MultiTapeTM

def translate (x : GraphInput) : Task := make (mgraphOfInput x)

theorem translate_time : ComputableInPolyTime translate encGraphInput EA :=
  make_time.comp mgraphOfInput_polytime

theorem translate_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {s : Fin n} (hs : s.val = 0) :
    translate (graphInput G) = schedule (v n) G s (allPairs n) := by
  rw [translate,mgraphOfInput_graphInput,make,card_ofSimpleGraph,initial_eq G s hs,
    table_eq,options_eq]
  rfl

def solve (x : GraphInput) : Result := Controller.run (translate x)

theorem solve_time : ComputableInPolyTime solve encGraphInput EZ :=
  Controller.run_time.comp translate_time

theorem machine : RunsInPolyTime encGraphInput EZ solve :=
  runsInPolyTime_of_computableInPolyTime solve_time

theorem solve_correct {n : ℕ} {G : SimpleGraph (Fin n)}
    (hg : TwoConnected G) (hn : 4 ≤ n) :
    let result := recoverPair (v n) (allPairs n) (solve (graphInput G))
    let x := realify result.1
    let z := realify result.2
    Feasible G x ∧ Capped x ∧ cost x = LP G ∧ HalfOptimal x z ∧
        penalty z ≤ 2 * (LP G - n) := by
  classical
  let s : Fin n := ⟨0, by omega⟩
  rw [solve,translate_eq G (s:=s) rfl]
  simpa only [Fintype.card_fin] using
    schedule_correct (v n) hg (by simpa using hn) s (enumerates G)

theorem selection :
    RunsInPolyTime encGraphInput EZ solve ∧
    ∀ {n : ℕ} {G : SimpleGraph (Fin n)}, TwoConnected G → 4 ≤ n →
      let result := recoverPair (v n) (allPairs n) (solve (graphInput G))
      let x := realify result.1
      let z := realify result.2
      Feasible G x ∧ Capped x ∧ cost x = LP G ∧ HalfOptimal x z ∧
        penalty z ≤ 2 * (LP G - n) ∧
        ∃ C : Cover G, (C.defect : ℝ) ≤ penalty z := by
  refine ⟨machine,?_⟩
  intro n G hg hn
  obtain ⟨hx,hc,he,hz,hb⟩ := solve_correct hg hn
  obtain ⟨P,hp⟩ := prepared_from_selection hx hz
  obtain ⟨C,hC⟩ := P.cover hx
  exact ⟨hx,hc,he,hz,hb,C,hC.trans_eq hp⟩

end Poly.Face.Raw
