import Poly.RelayGraph

namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime Gap.Links Gap.Labelled Gap.Circle.Stem
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r k : C.Piece}
    {v : Fin n} {S : List ℕ} {T : Rows} {P : Fin n → Finset X.Wire}
    {L : ∀ k, Option (X.Pivot k)}

attribute [local instance 2500] SetLike.instFintype

noncomputable def baseEnds (X : Wiring C.packing G) : Ends C.Piece ↥X.labels :=
  ⟨startF (Ear.host C.packing G) X.labels,stopF (Ear.host C.packing G) X.labels⟩

theorem joins_iff (e : ↥X.labels) (x y : C.Piece) :
    (baseEnds X).joins e x y ↔
    (C.owner (X.start e) = x ∧ C.owner (X.stop e) = y) ∨
    (C.owner (X.start e) = y ∧ C.owner (X.stop e) = x) := by
  have hd : (Ear.host C.packing G).joins e.val (C.owner (X.start e)) (C.owner (X.stop e)) :=
    X.directed e
  simp only [baseEnds,Ends.joins,startF,stopF] at *
  grind

theorem read_quotient (h : Recorded d C) (hw : Written d C X w) (ho : Downward X) :
    Read (name d C) (pieces d) (quotient (graphInput G,d) w) (Separation.graph (baseEnds X)) := by
  refine ⟨name_inj h,fun _ => mem_pieces h,?_⟩
  intro x y
  rw [quotient,order_eq h,row_joined ((pieces_valid h).2 _ (name_mem h x))
    ((pieces_valid h).2 _ (name_mem h y))]
  simp only [joined,Bool.and_eq_true,bne_iff_ne,(name_inj h).ne_iff,List.any_eq_true,
    List.mem_map,Bool.or_eq_true,beq_iff_eq]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨_,⟨z,hz,rfl⟩,ha⟩
    obtain ⟨e,rfl⟩ := (reads_selected h hw z).mp hz
    exact ⟨e,(joins_iff e _ _).mpr (by simpa only [read_arrow h hw ho,Prod.mk.injEq,
      (name_inj h).eq_iff] using ha)⟩
  rintro ⟨e,he⟩
  refine ⟨_,⟨_,(reads_selected h hw _).mpr ⟨e,rfl⟩,rfl⟩,?_⟩
  simpa only [read_arrow h hw ho,Prod.mk.injEq,(name_inj h).eq_iff] using (joins_iff e _ _).mp he

end Poly.Layout.Physical.Remote
