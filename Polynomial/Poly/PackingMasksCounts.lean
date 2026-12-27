import Poly.PackingMasks

/-! # A criterion expressed entirely in terms of the two retained subgraphs

The vertex set U covers the unused vertices. The representatives T need
only meet each nontrivial component of the fractional rings together
with the unit cycles. Both sets are proof witnesses.
-/
namespace Poly.PackingMasks
open GraphicTSP GraphicTSP.Input GraphicTSP.MGraph Finset Gap Gap.Slots Gap.Contraction
open Poly.Trim Poly.Repair
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}

theorem used_iff (C : Cover G) (i : Fin n) :
    (neigh (rings C) i).Nonempty ↔ C.Corner i ∨ ¬ Plain (part C.units i) := by
  constructor
  · rintro ⟨j,hj⟩
    rcases mem_neigh.mp hj with h|h
    · exact .inl ⟨j,mem_neigh.mpr h⟩
    exact .inr fun hh => (plain_iff _ _).mp hh j h
  rintro (⟨j,hj⟩|h)
  · exact ⟨j,mem_neigh.mpr (.inl (mem_neigh.mp hj))⟩
  obtain ⟨j,hj⟩ := card_pos.mp ((show 0 < 2 by decide).trans_le (Contraction.degree h))
  exact ⟨j,mem_neigh.mpr (.inr (mem_neigh.mp hj))⟩

theorem class_eq (hd : Recorded d C) {i j : Fin n} (h : (rings C).Reachable i j) :
    (ofSimpleGraph G).classOf (selectedEdges G d) i.val =
    (ofSimpleGraph G).classOf (selectedEdges G d) j.val := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  have base (u v : Fin n) (h : (rings C).Adj u v) :
      (ofSimpleGraph G).classOf (selectedEdges G d) u.val =
      (ofSimpleGraph G).classOf (selectedEdges G d) v.val := by
    apply (classOf_eq_classOf_iff (List.mem_range.mpr v.isLt)).mpr
    obtain ⟨e,he⟩ := (labels G).full u v (rings_host C h)
    rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact linked_ends (G:=ofSimpleGraph G) (e:=e) ((reads hd e).mpr h)
    exact linked_ends' (G:=ofSimpleGraph G) (e:=e) ((reads hd e).mpr h.symm)
  induction h with
  | refl => rfl
  | tail _ ha ih => exact ih.trans (base _ _ ha)

theorem isolates_le (hd : Recorded d C) (U : Finset (Fin n))
    (hu : ∀ i, ¬ C.Corner i → Plain (part C.units i) → i ∈ U) :
    isolated G d ≤ U.card := by
  unfold isolated MGraph.isolated
  refine le_trans (b:=(U.image Fin.val).card) (card_le_card ?_) card_image_le
  intro v hv
  obtain ⟨h,hv⟩ := mem_filter.mp hv
  let i : Fin n := ⟨v,List.mem_range.mp (List.mem_toFinset.mp h)⟩
  have hz := (degree hd i).symm.trans hv
  have hn : ¬ (C.Corner i ∨ ¬ Plain (part C.units i)) :=
    fun hh => (card_pos.mpr ((used_iff C i).mpr hh)).ne' hz
  exact mem_image.mpr ⟨i,hu i (fun hi => hn (.inl hi)) (by_contra fun hi => hn (.inr hi)),rfl⟩

theorem cycles_le (hd : Recorded d C) (T : Finset (Fin n))
    (ht : ∀ i, C.Corner i ∨ ¬ Plain (part C.units i) →
      ∃ j ∈ T, (rings C).Reachable i j) :
    cycles G d ≤ T.card := by
  let f := fun i : Fin n => (ofSimpleGraph G).classOf (selectedEdges G d) i.val
  unfold cycles MGraph.cycles
  refine le_trans (b:=(T.image f).card) (card_le_card ?_) card_image_le
  intro A hA
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hA
  obtain ⟨h,hv⟩ := mem_filter.mp hv
  let i : Fin n := ⟨v,List.mem_range.mp (List.mem_toFinset.mp h)⟩
  obtain ⟨j,hj,hij⟩ := ht i ((used_iff C i).mp (card_pos.mp (hv.trans_eq (degree hd i))))
  exact mem_image.mpr ⟨j,hj,(class_eq hd hij).symm⟩

theorem bounds_of_representatives (hg : TwoConnected G) (hn : 4 ≤ n) (hd : Recorded d C)
    (U T : Finset (Fin n))
    (hu : ∀ i, ¬ C.Corner i → Plain (part C.units i) → i ∈ U)
    (ht : ∀ i, C.Corner i ∨ ¬ Plain (part C.units i) →
      ∃ j ∈ T, (rings C).Reachable i j)
    (h : 6 * T.card + 3 * U.card ≤ n + 2 + 2 * C.defect) :
    Bounds C (generator (graphInput G,d)) := by
  have := cycles_le hd T ht
  have := isolates_le hd U hu
  apply bounds hg hn hd
  unfold Good
  omega

end Poly.PackingMasks
