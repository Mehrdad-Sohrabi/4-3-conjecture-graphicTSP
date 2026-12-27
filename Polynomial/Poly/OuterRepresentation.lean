import Poly.OuterSlots

/-! # Correctness of the computed split graph and length accounting -/

namespace Poly.Outer.Requests
open GraphicTSP Finset Gap.Labelled Gap.Missing
open Poly.Coupling Poly.Coupling.Stack Poly.Coupling.Stack.Bits
variable {V E : Type} {a b : E → V} {G : MGraph} {R : Table}
  {d : Encoding a b G} {P : V → Finset E} (h : Requests d R P)

theorem original_index (e : E) : (h.positions (.inl e)).val = (d.idx e).val := rfl

theorem stem_index (u : Site P) : (h.positions (.inr u)).val =
    G.edges.length + (sites G R).idxOf (d.name u.val) := rfl

variable [DecidableEq E]

theorem ends (f : Label P) : (split (G,R)).ends (h.positions f) =
    (extended d.name (tail P a f),extended d.name (head P b f)) := by
  cases f with
  | inl e =>
    have he : G.endsN (d.idx e).val = G.ends (d.idx e) := by
      simp [MGraph.endsN,MGraph.ends,List.getD_eq_getElem?_getD]
    have hi : (h.positions (.inl e)).val < G.edges.length := (d.idx e).isLt
    rw [old_edge _ hi,h.original_index,adjusted,he,d.ends]
    exact Prod.ext (h.pin_eq _ _) (h.pin_eq _ _)
  | inr v =>
    have hi : G.edges.length ≤ (h.positions (.inr v)).val := Nat.le_add_right _ _
    have hp := List.idxOf_lt_length_of_mem ((h.active v.val).mpr v.property)
    rw [stem_edge _ hi,h.stem_index,Nat.add_sub_cancel_left,List.getD_eq_getElem _ _ hp,
      List.getElem_idxOf hp]
    rfl

noncomputable def encoding : Encoding (tail P a) (head P b) (split (G,R)) where
  name := extended d.name
  idx := h.positions
  nodup := split_nodup d.nodup _
  vertices := split_vertices d R
  ends := h.ends

variable [Fintype V] [DecidableEq V] [Fintype E]
include h

theorem split_spec (hl : ∀ e, a e ≠ b e) (hs : Bundle P a b) (hb : noBridge a b) :
    Spec (split (G,R)) (law (split (G,R))) :=
  spec (h.encoding.wf (loopless P a b hl))
    (h.encoding.no_bridge (split_bundles P a b hl hs hb))

end Poly.Outer.Requests
