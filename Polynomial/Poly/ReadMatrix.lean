import Poly.Incidence
import GraphicTSP.Found.Sol.Tour
import GraphicTSP.Found.Graph.Euler

/-! # From the matrix tour to the Euler algorithm
The labels are in the order of adjacent pairs in the decoded graph.
-/
namespace Poly
open GraphicTSP Finset
variable {n : ℕ} (G : SimpleGraph (Fin n))
noncomputable section

def leftEnd (e : (ofSimpleGraph G).Edge) : Fin n :=
  ⟨((ofSimpleGraph G).ends e).1, List.mem_range.mp ((wf_ofSimpleGraph G).fst_mem e)⟩

def rightEnd (e : (ofSimpleGraph G).Edge) : Fin n :=
  ⟨((ofSimpleGraph G).ends e).2, List.mem_range.mp ((wf_ofSimpleGraph G).snd_mem e)⟩

lemma ordered (e : (ofSimpleGraph G).Edge) :
    leftEnd G e < rightEnd G e ∧ G.Adj (leftEnd G e) (rightEnd G e) := by
  obtain ⟨i,j,h,ha,he⟩ := (mem_edges_ofSimpleGraph G).mp ((ofSimpleGraph G).ends_mem e)
  have hi : leftEnd G e = i := Fin.ext (congrArg Prod.fst he)
  have hj : rightEnd G e = j := Fin.ext (congrArg Prod.snd he)
  rw [hi,hj]
  exact ⟨h,ha⟩

lemma lookup {i j : Fin n} (h : i < j) (ha : G.Adj i j) :
    ∃ e, leftEnd G e = i ∧ rightEnd G e = j := by
  have hm : (i.val,j.val) ∈ (ofSimpleGraph G).edges :=
    (mem_edges_ofSimpleGraph G).mpr ⟨i,j,h,ha,rfl⟩
  obtain ⟨e,he⟩ := List.mem_iff_get.mp hm
  exact ⟨e,Fin.ext (congrArg Prod.fst he),Fin.ext (congrArg Prod.snd he)⟩

def labels : Edges G (ofSimpleGraph G).Edge where
  a := leftEnd G
  b := rightEnd G
  valid e := (ordered G e).2
  unique e f := by
    rintro (⟨h,k⟩|⟨h,k⟩)
    · apply (nodup_edges_ofSimpleGraph (G:=G)).get_inj_iff.mp
      exact Prod.ext (congrArg Fin.val h) (congrArg Fin.val k)
    · have hlt := (ordered G e).1
      rw [h,k] at hlt
      exact (not_lt_of_ge (ordered G f).1.le hlt).elim
  full i j ha := by
    rcases lt_or_gt_of_ne ha.ne with h|h
    · obtain ⟨e,he⟩ := lookup G h ha
      exact ⟨e,Or.inl he⟩
    · obtain ⟨e,he⟩ := lookup G h ha.symm
      exact ⟨e,Or.inr he⟩

def encodeMatrix (t : Fin n → Fin n → ℕ) : List ℕ :=
  List.ofFn ((labels G).mult t)

theorem translates {t : Fin n → Fin n → ℕ} (ht : Gap.Tour G t) :
    (ofSimpleGraph G).IsTour ((ofSimpleGraph G).mult (encodeMatrix G t)) ∧
    ((encodeMatrix G t).sum : ℝ) = Gap.length t := by
  unfold encodeMatrix
  rw [MGraph.mult_ofFn, List.sum_ofFn]
  refine ⟨⟨?_,?_⟩,(labels G).size ht⟩
  · intro v hv
    let i : Fin n := ⟨v,List.mem_range.mp hv⟩
    have he := (labels G).degree ht i
    have hi (e : (ofSimpleGraph G).Edge) : (ofSimpleGraph G).Incident e v ↔
        (labels G).a e = i ∨ (labels G).b e = i := by
      rw [MGraph.incident_iff, Fin.ext_iff, Fin.ext_iff]
      rfl
    have hdeg : (ofSimpleGraph G).degOf ((labels G).mult t) v = Gap.deg t i := by
      rw [← he, MGraph.degOf]
      exact sum_congr rfl fun e _ => if_congr (hi e) rfl rfl
    rw [hdeg]
    exact ht.even i
  · intro u hu v hv
    let S := fun e => 0 < (labels G).mult t e
    let R := fun i j : Fin n => (ofSimpleGraph G).Linked S i.val j.val
    have hr : Equivalence R := ⟨fun i => MGraph.Linked.refl S i.val,
      fun h => MGraph.Linked.symm h, fun h k => MGraph.Linked.trans h k⟩
    exact (labels G).connected ht hr (fun _ h => MGraph.linked_ends h)
      ⟨u,List.mem_range.mp hu⟩ ⟨v,List.mem_range.mp hv⟩

theorem ordered_walk {t : Fin n → Fin n → ℕ} (ht : Gap.Tour G t) (hn : 2 ≤ n) :
    IsTourOutput G ((ofSimpleGraph G).eulerWalk (encodeMatrix G t)) ∧
    (((ofSimpleGraph G).eulerWalk (encodeMatrix G t)).length : ℝ) = Gap.length t := by
  have h := (translates G ht).1
  rw [encodeMatrix, MGraph.mult_ofFn] at h
  obtain ⟨hw,he⟩ := isTourOutput_eulerWalk G hn h
  exact ⟨hw, by rw [encodeMatrix, he]; exact (labels G).size ht⟩

end
end Poly
