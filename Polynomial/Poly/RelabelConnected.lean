import Poly.Relabel

/-! The nonseparable multigraph condition of the rooted block algorithm
implies the deletion-cut condition on consecutive labels. -/
namespace Poly.Block.Chart
open GraphicTSP Finset
variable {n : ℕ} {G : SimpleGraph (Fin n)} {b : Entry} (L : Chart G b)

theorem sub_edge (e : ((ofSimpleGraph G).sub b.2.1 b.2.2).Edge) :
    ∃ i j, L.labelled.Adj i j ∧ ((ofSimpleGraph G).sub b.2.1 b.2.2).ends e =
      ((L.namesAt i).val,(L.namesAt j).val) := by
  have he : e.val < b.2.2.length := by simpa using e.isLt
  let k : Indices b := ⟨b.2.2[e.val],List.mem_toFinset.mpr (List.getElem_mem _)⟩
  obtain ⟨i,hi⟩ := L.namesAt.surjective (L.src k)
  obtain ⟨j,hj⟩ := L.namesAt.surjective (L.dst k)
  refine ⟨i,j,⟨k,Or.inl ⟨hi.symm,hj.symm⟩⟩,?_⟩
  rw [MGraph.sub_ends,hi,hj]
  rfl

theorem two (hs : ((ofSimpleGraph G).sub b.2.1 b.2.2).Nonsep) (hn : 4 ≤ b.2.1.length) :
    Gap.TwoConnected L.labelled := by
  let H := (ofSimpleGraph G).sub b.2.1 b.2.2
  intro z S hz hne hp
  let name := fun i => (L.namesAt i).val
  let keep := b.2.1.erase (name z)
  have hm (i) (hi : i ≠ z) : name i ∈ keep :=
    (List.mem_erase_of_ne (fun h => hi (L.labels_inj h))).mpr (L.labels_mem i)
  have avoid (i) (h : name i ∈ keep) : i ≠ z := by
    rintro rfl
    exact L.nodup.not_mem_erase h
  obtain ⟨u,hu⟩ := hne
  obtain ⟨v,hv,hvz⟩ := hp
  have h3 : 3 ≤ H.card := Nat.le_trans (by decide : 3 ≤ 4) hn
  have hconn := hs.2 h3 (name z) (L.labels_mem z)
  have hlink : H.Linked (H.IsInside keep) (name u) (name v) :=
    MGraph.isConnected_induce_iff.mp hconn _ (L.labels_mem u) (hm u (fun h => hz (h ▸ hu)))
      _ (L.labels_mem v) (hm v hvz)
  let P (k : ℕ) := ∃ i ∈ S, name i = k
  have he (i) : P (name i) ↔ i ∈ S :=
    ⟨fun ⟨j,hj,he⟩ => (L.labels_inj he) ▸ hj,fun h => ⟨i,h,rfl⟩⟩
  by_contra! hno
  have same (e : H.Edge) (hin : H.IsInside keep e) : P (H.ends e).1 ↔ P (H.ends e).2 := by
    obtain ⟨i,j,hij,hends⟩ := L.sub_edge e
    change H.ends e = (name i,name j) at hends
    rw [MGraph.IsInside,hends] at hin
    rw [hends,he,he]
    exact ⟨fun hi => by_contra (fun hj => hno i hi j hj (avoid j hin.2) hij),
      fun hj => by_contra (fun hi => hno j hj i hi (avoid i hin.1) hij.symm)⟩
  exact hv ((he v).mp ((hlink.iff_of_forall same).mp ((he u).mpr hu)))

end Poly.Block.Chart
