import Poly.TrimGrid
import Poly.TrimPrepare
import Poly.TrimCover

/-! Complete binary-input algorithm for the initial cover of a block.
The returned rows are the unit graph, the remaining half-edge graph,
the list of payment vertices and the directed marks. -/
namespace Poly.Trim
open Gap Gap.Slots GraphicTSP GraphicTSP.Input
open Face.Raw Face

variable {n : ℕ} {Z X : Grid} {G : SimpleGraph (Fin n)}

/-- Representation of all four data fields. -/
def Encodes (p : Output) (C : Cover G) :=
  Codes p.1.1.1 C.U ∧ Codes p.1.1.2 C.F ∧
    C.P = elems n p.1.2 ∧ C.m = marks n p.2

theorem prepared (hx : Feasible G (readGrid n X))
    (hz : HalfOptimal (readGrid n X) (readGrid n Z)) :
    let p := prepare (n,X,Z)
    ∃ D : Prepared G (readGrid n X), Codes p.1.1 D.U ∧ Codes p.1.2 D.F ∧
      Clean n p.1.2 ∧ D.P = elems n p.2 ∧ D.budget = penalty (readGrid n Z) := by
  let A := layer n Z (1/2)
  let H := highs n X A
  let D := update n A H
  have hu : Unsplit (readGrid n Z) := fun i => by rcases hz.frac_degree i with h|h <;> omega
  have ha := initial_codes hz
  have hs := starts_highs ha (layer_clean _ _ _) X
  have hd : Change (readGrid n X) (halves (readGrid n Z)) (readGrid n D) := by
    rw [show D = update n A H from rfl,read_update]
    exact change_spec ha (hz.cycles hu) (hz.rings_rigid hu) hs
  obtain ⟨Q,h1,h2,h3,h4⟩ := prepare_data hz hu hd hx
  refine ⟨Q,?_,?_,layer_clean _ _ _,?_,h4⟩
  · rw [h1]
    exact unit_codes hz D hd
  · rw [h2]
    exact rest_codes hz D hd
  rw [h3]
  exact (pay_eq n D).symm

theorem round_spec (hx : Feasible G (readGrid n X))
    (hz : HalfOptimal (readGrid n X) (readGrid n Z)) :
    ∃ C : Cover G, Encodes (roundCover (n,X,Z)) C ∧ (C.defect : ℝ) ≤ penalty (readGrid n Z) := by
  obtain ⟨Q,hu,hf,hb,hp,hq⟩ := prepared hx hz
  obtain ⟨C,h1,h2,h3,h4,h5⟩ := as_cover Q hx hu hf hb
  refine ⟨C,⟨?_,?_,h3.trans hp,h4⟩,h5.trans_eq hq⟩
  · rw [h2]; exact hu
  rw [h1]; exact hf

theorem solve_spec (hg : TwoConnected G) (hn : 4 ≤ n) :
    ∃ C : Cover G, Encodes (solve (graphInput G)) C ∧
      (C.defect : ℝ) ≤ 2 * (LP G - n) := by
  have h := Sparse.matrices_correct hg hn
  let out := Sparse.matrices (graphInput G)
  obtain ⟨C,hc,he⟩ := round_spec (X:=out.1) (Z:=out.2) h.1 h.2.2.2.1
  rw [solve,numVerts_graphInput]
  exact ⟨C,hc,he.trans h.2.2.2.2⟩

theorem cover_machine :
    RunsInPolyTime encGraphInput EO solve ∧
    ∀ {n : ℕ} {G : SimpleGraph (Fin n)}, TwoConnected G → 4 ≤ n →
      ∃ C : Cover G, Encodes (solve (graphInput G)) C ∧
        (C.defect : ℝ) ≤ 2 * (LP G - n) :=
  ⟨solve_machine,fun hg hn => solve_spec hg hn⟩

end Poly.Trim
