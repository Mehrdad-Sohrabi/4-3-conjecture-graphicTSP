import Poly.FamilyLift

/-! # The nonseparability supplied by the block algorithm implies
bridgelessness of the induced graph on any block of order at least three.

The stored block can use a different edge ordering from the induced
graph. Only the existence of an endpoint-preserving map is needed.
-/
namespace Poly.Block.Family
open GraphicTSP GraphicTSP.MGraph

theorem transfer {H J : MGraph} (h : H.Nonsep) (hw : H.WF) (hj : J.WF)
    (hv : ∀ x, x ∈ J.verts → x ∈ H.verts) (hs : 3 ≤ H.card)
    (f : H.Edge → J.Edge) (hf : ∀ e, J.ends (f e) = H.ends e) :
    J.IsBridgeless := by
  refine ⟨fun x hx y hy => Linked.map_edges f hf (fun _ _ => trivial)
    (h.1 x (hv _ hx) y (hv _ hy)),?_⟩
  intro e
  have ht : ∃ z ∈ H.verts, z ≠ (J.ends e).1 ∧ z ≠ (J.ends e).2 := by
    by_contra! hn
    have hh : H.verts.toFinset ⊆ {(J.ends e).1,(J.ends e).2} := by
      intro x hx
      by_cases he : x = (J.ends e).1
      · simp [he]
      simp [hn x (List.mem_toFinset.mp hx) he]
    have hle := Finset.card_le_card hh
    rw [List.toFinset_card_of_nodup hw.1,Finset.card_pair (hj.fst_ne_snd e)] at hle
    exact (not_le_of_gt hs) hle
  obtain ⟨z,hz,hz1,hz2⟩ := ht
  have links (x : ℕ) (hx : x ∈ J.verts) (a : ℕ) (ha : J.Incident e a)
      (hxa : x ≠ a) (hza : z ≠ a) : J.Linked (fun j => j ≠ e) x z := by
    have hac := h.2 hs a (hv _ (hj.mem_of_incident ha))
    have hp := isConnected_induce_iff.mp hac x (hv _ hx)
      ((List.mem_erase_of_ne hxa).mpr (hv _ hx)) z hz ((List.mem_erase_of_ne hza).mpr hz)
    refine Linked.map_edges f hf ?_ hp
    intro i hi he
    rw [← he,MGraph.incident_iff,hf] at ha
    rcases ha with h1|h2
    · exact hw.1.not_mem_erase (h1 ▸ hi.1)
    exact hw.1.not_mem_erase (h2 ▸ hi.2)
  have all (x : ℕ) (hx : x ∈ J.verts) : J.Linked (fun j => j ≠ e) x z := by
    by_cases h1 : x = (J.ends e).1
    · exact links x hx _ (Or.inr rfl) (h1 ▸ hj.fst_ne_snd e) hz2
    exact links x hx _ (Or.inl rfl) h1 hz1
  exact fun x hx y hy => (all x hx).trans (all y hy).symm

variable {n : ℕ} {G : SimpleGraph (Fin n)} {b : Entry}

theorem bridge (L : Chart G b) (h : ((ofSimpleGraph G).sub b.2.1 b.2.2).Nonsep)
    (hs : 3 ≤ b.2.1.length) : (part (ofSimpleGraph G,b)).IsBridgeless := by
  let H := ofSimpleGraph G
  let J := H.sub b.2.1 b.2.2
  have hw : H.WF := wf_ofSimpleGraph G
  have hj : J.WF := hw.sub L.nodup L.ok
  have hu : ∀ i ∈ b.2.2, i < H.edges.length := fun i hi => (L.ok i hi).1
  have hi (e : J.Edge) : H.IsInside b.2.1 (H.subEdge b.2.1 b.2.2 hu e) := by
    rw [IsInside,← sub_ends_eq]
    exact ⟨hj.fst_mem e,hj.snd_mem e⟩
  exact transfer h hj (hw.induce _) (fun _ hx => (mem_induce_verts.mp hx).2) hs
    (fun e => H.toInduce _ _ (hi e)) (fun e => by
      dsimp only [part]
      rw [induce_ends,induceEdge_toInduce,sub_ends_eq hu])

end Poly.Block.Family
