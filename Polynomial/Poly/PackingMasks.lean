import Poly.PackingMasksCore
import Poly.PackingMasksRead

/-! # A computed even cover and its exact tour cost

A cycle contributes two to the excess and an isolated vertex contributes
one. When three times the excess is at most n + 2 + twice the defect,
this single candidate meets the full target for the recorded cover.
-/
namespace Poly.PackingMasks
open GraphicTSP GraphicTSP.Input GraphicTSP.MGraph Gap Gap.Slots Finset
open Poly.Trim Poly.Repair

variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}

noncomputable def selectedEdges (G : SimpleGraph (Fin n)) (d : Record) :=
  (ofSimpleGraph G).bits (mask (ofSimpleGraph G) d)

noncomputable def cycles (G : SimpleGraph (Fin n)) (d : Record) :=
  (ofSimpleGraph G).cycles (selectedEdges G d)

noncomputable def isolated (G : SimpleGraph (Fin n)) (d : Record) :=
  (ofSimpleGraph G).isolated (selectedEdges G d)

def Good (C : Cover G) (d : Record) :=
  6 * cycles G d + 3 * isolated G d ≤ n + 2 + 2 * C.defect

theorem reads (hd : Recorded d C) (e : (ofSimpleGraph G).Edge) :
    selectedEdges G d e = true ↔ (rings C).Adj ((labels G).a e) ((labels G).b e) := by
  have he : ((labels G).b e).val ∈ row (selected d) ((labels G).a e).val ↔ _ :=
    (selected_codes hd).2 ((labels G).a e) ((labels G).b e)
  rw [← he]
  simp [selectedEdges,mask,bits,List.getD_eq_getElem?_getD,e.isLt]
  rfl

theorem degree (hd : Recorded d C) (i : Fin n) :
    (ofSimpleGraph G).degOf ((ofSimpleGraph G).ind (selectedEdges G d)) i.val =
      (neigh (rings C) i).card := degree_eq (rings_host C) (reads hd) i

theorem even_cover (hd : Recorded d C) :
    (ofSimpleGraph G).IsEvenCover (selectedEdges G d) := by
  intro v hv
  rw [degree hd ⟨v,List.mem_range.mp hv⟩]
  exact degrees C _

theorem candidate_eq (G : SimpleGraph (Fin n)) (d : Record) :
    candidate (graphInput G,d) =
      (ofSimpleGraph G).tourOfCover (mask (ofSimpleGraph G) d) := by
  simp [candidate,mgraphOfInput_graphInput]

theorem size_eq (G : SimpleGraph (Fin n)) (d : Record) :
    (ofSimpleGraph G).size ((ofSimpleGraph G).mult (candidate (graphInput G,d))) =
      (candidate (graphInput G,d)).sum := by
  rw [candidate_eq]
  exact Coupling.Physical.build_size (ofSimpleGraph G) (true,mask (ofSimpleGraph G) d)

theorem tour (hc : G.Connected) (hn : 2 ≤ n) (hd : Recorded d C) :
    (ofSimpleGraph G).IsTour ((ofSimpleGraph G).mult (candidate (graphInput G,d))) := by
  rw [candidate_eq]
  exact isTour_tourOfCover (wf_ofSimpleGraph G) (isSimpleConn_ofSimpleGraph hn hc).2.1
    (even_cover hd)

theorem exact_cost (hc : G.Connected) (hn : 2 ≤ n) (hd : Recorded d C) :
    (candidate (graphInput G,d)).sum + 2 = n + (2 * cycles G d + isolated G d) := by
  rw [← size_eq,candidate_eq]
  have h := size_tourOfCover (F:=mask (ofSimpleGraph G) d) (wf_ofSimpleGraph G)
    (isSimpleConn_ofSimpleGraph hn hc).2.1 (by rw [card_ofSimpleGraph];omega) (even_cover hd)
  rw [card_ofSimpleGraph] at h
  exact h

noncomputable def witness (G : SimpleGraph (Fin n)) (d : Record) :=
  unpack G ((ofSimpleGraph G).mult (candidate (graphInput G,d)))

theorem witness_cost (G : SimpleGraph (Fin n)) (d : Record) :
    Gap.length (witness G d) = ((candidate (graphInput G,d)).sum : ℝ) := by
  rw [witness,unpack_cost,size_eq]

theorem supports (G : SimpleGraph (Fin n)) (d : Record) :
    Supports G (generator (graphInput G,d)) (witness G d) := by
  simp only [generator,mgraphOfInput_graphInput]
  refine ⟨_,List.mem_singleton_self _,?_⟩
  rw [witness,unpack_mult,candidate_eq]
  exact (Coupling.Physical.keeps_bits (ofSimpleGraph G) (true,mask (ofSimpleGraph G) d)).symm

theorem good_iff (hc : G.Connected) (hn : 2 ≤ n) (hd : Recorded d C) :
    Good C d ↔ 3 * (candidate (graphInput G,d)).sum + 4 ≤ 4 * n + 2 * C.defect := by
  have := exact_cost hc hn hd
  unfold Good
  omega

theorem bounds_of_connected (hc : G.Connected) (hn : 2 ≤ n) (hd : Recorded d C)
    (h : Good C d) : Bounds C (generator (graphInput G,d)) := by
  have ht : Gap.Tour G (witness G d) := unpack_tour (tour hc hn hd)
  refine ⟨Unit,inferInstance,fun _ => 1,fun _ => witness G d,by simp,by simp,fun _ => ht,
    fun _ => supports G d,?_⟩
  have hs : 3 * ((candidate (graphInput G,d)).sum : ℝ) + 4 ≤
      4 * (n:ℝ) + 2 * C.defect := by exact_mod_cast (good_iff hc hn hd).mp h
  simp
  rw [witness_cost]
  linarith

theorem bounds (hg : TwoConnected G) (hn : 4 ≤ n) (hd : Recorded d C) (h : Good C d) :
    Bounds C (generator (graphInput G,d)) :=
  bounds_of_connected (hg.connected (by simp;omega)) (by omega) hd h

end Poly.PackingMasks
