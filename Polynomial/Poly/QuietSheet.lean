import Poly.RedRunOptions
import Poly.RedManyMenu
import Poly.UnlockPatchesDraw
import Poly.UnlockRegister

/-! Both tour and open path witnesses for each detached shore.
All coordinates, including the positions of both boundary wires, refer to the original graph. -/
namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical
open Poly.Weave
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r k : C.Piece}
    {v : Fin n} {S : Finset ↥(fiber k)} {T : Rows} {P : Fin n → Finset X.Wire}
    {L : ∀ k, Option (X.Pivot k)}
variable {h : Recorded d C} {hw : Written d C X w} {D : List ℕ}

open Poly.Unlock Poly.Unlock.Seam Poly.Unlock.Register Poly.Block Gap.Slots
variable {p q : ↥(fiber k)}

abbrev Sheet := (List ℕ × ℕ × ℕ) × Trim.Pair
abbrev ESheet := encPair (encPair EL (encPair encUnary encUnary)) Trim.EP

def shade (n : ℕ) (V L : List ℕ) (B : Rows) : Rows :=
  Unlock.fill n fun i j =>
    if V.contains i && V.contains j then Bud.slip L B (V.idxOf i) (V.idxOf j) else 0

def sheet (H : MGraph) (V : List ℕ) (z : Detached.Entry) : Sheet :=
  let pos := fun i j => H.edges.idxOf (sorted (V.getD i 0) (V.getD j 0))
  ((z.2.1.map fun i => V.getD i 0,pos z.1.1.1 z.1.2.1,pos z.1.1.2 z.1.2.2),
    shade H.verts.length V z.2.1 z.2.2.1,shade H.verts.length V z.2.1 z.2.2.2)

def sheets (p : Layout.Input) (w : Solution) (i : ℕ) :=
  let V := vertices p.2 i
  (Detached.list (Seam.induced (packing p.2) V)).map (sheet (Physical.graph p w.1) V)

theorem shade_time : ComputableInPolyTime
    (fun x : ℕ × List ℕ × List ℕ × Rows => shade x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair EL (encPair EL Trim.ER))) Trim.ER := by
  unfold shade
  apply Unlock.fill_time
  · exact fst _ _
  unfold Bud.slip matrixEntry Trim.ER EL
  fun_prop

set_option maxHeartbeats 1200000 in
theorem sheet_time : ComputableInPolyTime
    (fun x : (MGraph × List ℕ) × Detached.Entry => sheet x.1.1 x.1.2 x.2)
    (encPair (encPair encMGraph EL) Detached.EEntry) ESheet := by
  have hh := fst (encPair encMGraph EL) Detached.EEntry
  have hz := snd (encPair encMGraph EL) Detached.EEntry
  have hn := (length_list encUnary).comp (GraphicTSP.Matching.verts' hh.fst')
  have hl := hz.snd'.fst'
  refine ComputableInPolyTime.prod ?_ ((shade_time.comp
    (hn.prod (hh.snd'.prod (hl.prod hz.snd'.snd'.fst')))).prod
      (shade_time.comp (hn.prod (hh.snd'.prod (hl.prod hz.snd'.snd'.snd')))))
  simp only [sorted]
  unfold Detached.EEntry Unlock.EC PrismCost.encE EL
  polytime

set_option maxHeartbeats 1200000 in
theorem sheets_time : ComputableInPolyTime (fun x : Desk => sheets x.1.1 x.1.2 x.2)
    EDesk (encList ESheet) := by
  unfold sheets
  dsimp only
  have hx := fst EBookInput encUnary
  have hg := graph_time.comp (hx.fst'.prod hx.snd'.fst')
  have hv := row_time (fibers_time.comp hx.fst'.snd') (snd _ _)
  have ha := Seam.induced_time.comp ((packing_time.comp hx.fst'.snd').prod hv)
  have hm := fst EDesk Detached.EEntry
  exact mapWithInput (f:=fun x : Desk => sheet (Physical.graph x.1.1 x.1.2.1)
    (vertices x.1.1.2 x.2)) (Detached.list_time.comp ha)
      (sheet_time.comp (((hg.prod hv).comp hm).prod (snd _ _)))

end Poly.Layout.Physical.Remote
