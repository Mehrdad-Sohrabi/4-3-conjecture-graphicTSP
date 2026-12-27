import Poly.ParityMatrix

namespace Poly.Repair
open GraphicTSP GraphicTSP.MGraph GraphicTSP.Input GraphicTSP.PolyTime
open Poly.Block Gap.Labelled Finset
open Turing.MultiTapeTM ComputableInPolyTime

def mat (H : MGraph) (l : List ℕ) : Trim.Rows :=
  (List.range H.verts.length).map fun i => (List.range H.verts.length).map fun j =>
    ((List.range H.edges.length).map fun e =>
      (if j = (H.endsN e).2 then if i = (H.endsN e).1 then l.getD e 0 else 0 else 0) +
      (if j = (H.endsN e).1 then if i = (H.endsN e).2 then l.getD e 0 else 0 else 0)).sum

theorem mat_time : ComputableInPolyTime (fun q : MGraph × List ℕ => mat q.1 q.2)
    (encPair encMGraph (encList encUnary)) Trim.ER := by
  unfold mat Trim.ER Trim.EL endsN
  polytime

variable {n : ℕ} (G : SimpleGraph (Fin n))

theorem mat_eq (l : List ℕ) :
    tourMatrix n (mat (ofSimpleGraph G) l) = unpack G ((ofSimpleGraph G).mult l) := by
  let H := ofSimpleGraph G
  funext i j
  have hlen : H.verts.length = n := List.length_range
  change matrixEntry (mat H l) i.val j.val = _
  simp [mat,hlen,matrixEntry,i.isLt,j.isLt,-List.sum_map_add]
  rw [← List.sum_toFinset _ List.nodup_range]
  symm
  unfold unpack Gap.Labelled.matrix
  refine sum_bij (fun (e : (ofSimpleGraph G).Edge) _ => e.val) ?_ ?_ ?_ ?_
  · intro e _; exact List.mem_toFinset.mpr (List.mem_range.mpr e.isLt)
  · intro e _ e' _ h; exact Fin.ext h
  · intro k hk
    exact ⟨⟨k,List.mem_range.mp (List.mem_toFinset.mp hk)⟩,mem_univ _,rfl⟩
  · intro e _
    simp only [Fin.ext_iff,MGraph.mult,List.getD_eq_getElem?_getD]
    rw [H.endsN_eq e.isLt]; rfl

end Poly.Repair
