import Poly.SortedOriented

/-! # Address correspondence for arbitrary shared or projected bit rows -/
namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Weave
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Trim.Record} {w : Solution} {r : C.Piece}

theorem outgoing_iff (h : Recorded d C) (hw : Written d C X w) (z : Pair) :
    z ∈ outgoingEdges (graphInput G,d) w ↔ ∃ e : ↥X.labels, code e.val = z := by
  rw [outgoingEdges,List.mem_filter,List.contains_iff_mem,in_exterior h]
  constructor
  · rintro ⟨⟨e,rfl⟩,he⟩
    exact ⟨⟨e,(hw.1 e).mpr he⟩,rfl⟩
  rintro ⟨e,rfl⟩
  exact ⟨⟨_,rfl⟩,(hw.1 _).mp e.property⟩

noncomputable def pos (h : Recorded d C) (hw : Written d C X w) (e : ↥X.labels) :
    Fin (outgoingEdges (graphInput G,d) w).length :=
  ⟨_, List.idxOf_lt_length_of_mem ((outgoing_iff h hw _).mpr ⟨e,rfl⟩)⟩

theorem read_pos (h : Recorded d C) (hw : Written d C X w) (e : ↥X.labels) :
    (outgoingEdges (graphInput G,d) w).get (pos h hw e) = code e.val :=
  List.getElem_idxOf _

theorem pos_bijective (h : Recorded d C) (hw : Written d C X w) :
    Function.Bijective (pos h hw) := by
  constructor
  · intro i j he
    apply Subtype.ext
    apply code_inj
    rw [← read_pos h hw i,← read_pos h hw j,he]
  intro k
  let l := outgoingEdges (graphInput G,d) w
  have hn : l.Nodup := (exterior_nodup _).filter _
  obtain ⟨i,hi⟩ := (outgoing_iff h hw _).mp (l.get_mem k)
  exact ⟨i,hn.get_inj_iff.mp ((read_pos h hw i).trans hi)⟩

theorem addressed (h : Recorded d C) (hw : Written d C X w) (ho : Downward X) :
    Addressed X (addresses (graphInput G,d) w)
      (fun e => ((encoding h hw).idx (.inr e)).val) := by
  refine ⟨(Equiv.ofBijective _ (pos_bijective h hw)).trans
    (finCongr (by simp [addresses])),?_⟩
  intro e
  unfold addresses
  rw [List.get_eq_getElem,List.getElem_map]
  have he := read_pos h hw e
  rw [List.get_eq_getElem] at he
  change ((graph (graphInput G,d) w.1).edges.idxOf
      (outgoingEdges (graphInput G,d) w)[(pos h hw e).val],
    directed d w (outgoingEdges (graphInput G,d) w)[(pos h hw e).val]) = _
  rw [he,directed_eq h hw ho]
  change (_,_) = ((graph (graphInput G,d) w.1).edges.idxOf (serial X (.inr e)),_)
  rw [outside]

end Poly.Layout.Physical
