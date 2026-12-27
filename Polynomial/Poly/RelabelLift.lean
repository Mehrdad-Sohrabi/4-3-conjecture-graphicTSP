import Poly.RelabelCover

/-! A polynomial interface in the reverse direction. A tour represented
as an array on consecutive local labels can be copied back to the global
edge positions without increasing its length. -/
namespace Poly.Block
open GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime

def matrixEntry (t : Trim.Rows) (i j : ℕ) := (t.getD i []).getD j 0
def tourMatrix (k : ℕ) (t : Trim.Rows) (i j : Fin k) := matrixEntry t i.val j.val

def globalWrite (p : Call × Trim.Rows) : List ℕ :=
  let H := p.1.1
  let b := p.1.2
  (List.range H.edges.length).map fun e =>
    if b.2.2.contains e then
      matrixEntry p.2 (b.2.1.idxOf (H.endsN e).1) (b.2.1.idxOf (H.endsN e).2)
    else 0

theorem globalWrite_time : ComputableInPolyTime globalWrite
    (encPair encCall Trim.ER) (encList encUnary) := by
  unfold globalWrite matrixEntry encCall encEntry Trim.ER Trim.EL MGraph.endsN
  dsimp only
  polytime

theorem globalWrite_machine : RunsInPolyTime (encPair encCall Trim.ER) (encList encUnary)
    globalWrite := runsInPolyTime_of_computableInPolyTime globalWrite_time

namespace Chart
variable {n : ℕ} {G : SimpleGraph (Fin n)} {b : Entry} (L : Chart G b)

theorem index_val (i : Verts b) :
    b.2.1.idxOf i.val = (L.namesAt.symm i).val := by
  obtain ⟨j,rfl⟩ := L.namesAt.surjective i
  rw [L.namesAt.symm_apply_apply,L.namesAt_val,List.get_idxOf L.nodup]

noncomputable def backMatrix (t : Fin b.2.1.length → Fin b.2.1.length → ℕ) (i j : Verts b) :=
  t (L.namesAt.symm i) (L.namesAt.symm j)

theorem backMatrix_length (t : Fin b.2.1.length → Fin b.2.1.length → ℕ) :
    Gap.length (L.backMatrix t) = Gap.length t := by
  unfold backMatrix
  rw [Gap.length,Gap.length,relabel_total]

theorem backMatrix_tour {t : Fin b.2.1.length → Fin b.2.1.length → ℕ}
    (ht : Gap.Tour L.labelled t) : Gap.Tour L.host (L.backMatrix t) := by
  refine ⟨fun i j => ht.symm _ _,?_,?_,?_⟩
  · intro i j hij
    apply ht.supp
    simpa [labelled] using hij
  · intro i
    have he : Gap.deg (L.backMatrix t) i = Gap.deg t (L.namesAt.symm i) :=
      L.namesAt.symm.sum_comp (t (L.namesAt.symm i))
    rw [he]
    exact ht.even _
  intro S hs hn
  unfold backMatrix
  rw [relabel_cut]
  exact ht.conn _ hs.map (relabel_proper _ hn)

theorem write_eq (t : Trim.Rows) :
    (ofSimpleGraph G).mult (globalWrite ((ofSimpleGraph G,b),t)) =
      L.embed (L.backMatrix (tourMatrix b.2.1.length t)) := by
  funext e
  unfold globalWrite
  dsimp only
  rw [MGraph.mult,List.getD_eq_getElem _ _ (by simp [e.isLt]),List.getElem_map,List.getElem_range]
  by_cases he : e.val ∈ b.2.2
  · let k : Indices b := ⟨e.val,List.mem_toFinset.mpr he⟩
    have h1 := L.index_val (L.src k)
    have h2 := L.index_val (L.dst k)
    simp only [embed,List.mem_toFinset,List.contains_iff_mem,he,↓reduceDIte,↓reduceIte]
    change matrixEntry t (b.2.1.idxOf (L.src k).val) (b.2.1.idxOf (L.dst k).val) = _
    rw [h1,h2]
    rfl
  simp [embed,he]

theorem write_spec {t : Trim.Rows} (ht : Gap.Tour L.labelled (tourMatrix b.2.1.length t)) :
    let H := ofSimpleGraph G
    let x := globalWrite ((H,b),t)
    Realizes H b x ∧ (H.size (H.mult x) : ℝ) = Gap.length (tourMatrix b.2.1.length t) := by
  have h := L.backMatrix_tour ht
  constructor
  · apply realizes_of_conn _ (fun i hi => (L.ok i hi).2)
    rw [L.write_eq]
    exact L.embed_odd h
  rw [L.write_eq,L.embed_size h,L.backMatrix_length]

end Chart
end Poly.Block
