import Poly.Support

/-! # The LP support inherits the input degree bounds -/

namespace Poly.Support
open GraphicTSP GraphicTSP.Input Gap Gap.Slots Finset
variable {n : ℕ} {G : SimpleGraph (Fin n)} {H : MGraph} {v : ℕ}

/-- Comparison vertex by vertex for every ordered sublist, including the empty one. -/
theorem degree_sublist (hs : H.edges.Sublist (ofSimpleGraph G).edges) (x : Fin n) :
    H.deg x.val ≤ (neigh G x).card := by
  let ed := fun y : Fin n => (min x.val y.val,max x.val y.val)
  let A := univ.filter fun e : H.Edge => H.Incident e x.val
  have hi : Function.Injective H.ends := fun _ _ he =>
    ((nodup_edges_ofSimpleGraph (G:=G)).sublist hs).get_inj_iff.mp he
  have hsub : A.image H.ends ⊆ (neigh G x).image ed := by
    intro w hw
    obtain ⟨e,he,rfl⟩ := mem_image.mp hw
    have hinc := (mem_filter.mp he).2
    obtain ⟨i,j,hij,hg,he'⟩ := (mem_edges_ofSimpleGraph G).mp (hs.subset (H.ends_mem e))
    rw [MGraph.incident_iff,he'] at hinc
    rw [he']
    have hl : i.val ≤ j.val := hij.le
    rcases hinc with h|h
    · have hxi : x = i := Fin.ext h.symm
      subst x
      exact mem_image.mpr ⟨j,mem_neigh.mpr hg,by simp [ed,min_eq_left hl,max_eq_right hl]⟩
    have hxj : x = j := Fin.ext h.symm
    subst x
    exact mem_image.mpr ⟨i,mem_neigh.mpr hg.symm,by simp [ed,min_eq_right hl,max_eq_left hl]⟩
  have hle := (card_le_card hsub).trans card_image_le
  rw [card_image_of_injective A hi] at hle
  exact hle

theorem deg_le (hv : v ∈ (graph (graphInput G)).verts) (hd : ∀ x, (neigh G x).card ≤ 3) :
    (graph (graphInput G)).deg v ≤ 3 := by
  rw [verts,List.mem_range] at hv
  exact (degree_sublist (trace G).1 ⟨v,hv⟩).trans (hd _)

end Poly.Support
