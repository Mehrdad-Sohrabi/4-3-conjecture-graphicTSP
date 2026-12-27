import Poly.ParityCriterion

/-! # Counting incident selected labels and converting edge multiplicities to matrices -/

namespace Poly.PackingMasks
open GraphicTSP Finset Gap Gap.Slots Poly.Repair
variable {n : ℕ} {G K : SimpleGraph (Fin n)} {x : List Bool}

theorem degree_eq (hk : K ≤ G)
    (hm : ∀ e : (ofSimpleGraph G).Edge, (ofSimpleGraph G).bits x e = true ↔
      K.Adj ((labels G).a e) ((labels G).b e)) (i : Fin n) :
    (ofSimpleGraph G).degOf ((ofSimpleGraph G).ind ((ofSimpleGraph G).bits x)) i.val =
      (neigh K i).card := by
  let H := ofSimpleGraph G
  let L := labels G
  have hi (e : H.Edge) : H.Incident e i.val ↔ L.a e = i ∨ L.b e = i := by
    rw [MGraph.incident_iff,Fin.ext_iff,Fin.ext_iff]
    rfl
  rw [MGraph.degOf,← sum_filter]
  change (∑ e ∈ univ.filter (fun e => H.Incident e i.val), if H.bits x e then 1 else 0) = _
  rw [← card_filter,filter_filter]
  refine card_bij (fun e _ => L.other i e) ?_ ?_ ?_
  · intro e he
    obtain ⟨h1,h2⟩ := (mem_filter.mp he).2
    have ha := (hm e).mp h2
    apply mem_neigh.mpr
    rcases L.ends ((hi e).mp h1) with ⟨h,k⟩|⟨h,k⟩
    · rw [← k,← h]
      exact ha
    rw [← h,← k]
    exact ha.symm
  · intro e he f hf heq
    apply L.unique
    have h := L.ends ((hi e).mp (mem_filter.mp he).2.1)
    have k := L.ends ((hi f).mp (mem_filter.mp hf).2.1)
    grind
  intro j hj
  have h := mem_neigh.mp hj
  obtain ⟨e,he⟩ := L.full i j (hk h)
  refine ⟨e,mem_filter.mpr ⟨mem_univ _,(hi e).mpr (by tauto),(hm e).mpr ?_⟩,?_⟩
  · change K.Adj (L.a e) (L.b e)
    rcases he with ⟨hl,hr⟩|⟨hl,hr⟩
    · rwa [hl,hr]
    rw [hl,hr]
    exact h.symm
  have hn := h.ne
  unfold Edges.other
  grind

theorem unpack_mult (G : SimpleGraph (Fin n)) (m : (ofSimpleGraph G).Edge → ℕ) :
    (labels G).mult (unpack G m) = m := by
  let L := labels G
  funext e
  change (Gap.Labelled.matrix L.a L.b m (L.a e) (L.b e)) = m e
  rw [Gap.Labelled.matrix,sum_eq_single_of_mem e (mem_univ _)]
  · simp [(L.valid e).ne.symm]
  intro f _ hn
  have he : ¬((L.a f = L.a e ∧ L.b f = L.b e) ∨
      (L.a f = L.b e ∧ L.b f = L.a e)) := mt (L.unique _ _) hn
  split_ifs <;> grind

end Poly.PackingMasks
