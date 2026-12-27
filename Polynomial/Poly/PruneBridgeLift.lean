import Poly.RedManyMenu
import Poly.CutWidth
import Poly.WeaveFull

/-! # The simple graph on a numbered member after deleting up to three edges -/
namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Poly.Weave
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}

noncomputable def subGraph (d : Record) (C : Cover G) (k : C.Piece) (s : Trio) :
    SimpleGraph ↥(fiber k) where
  Adj x y := x ≠ y ∧
    ((x.val.val,y.val.val) ∈ (cut3 (room (graphInput G,d) (name d C k)) s).edges ∨
      (y.val.val,x.val.val) ∈ (cut3 (room (graphInput G,d) (name d C k)) s).edges)
  symm := ⟨fun _ _ hh => ⟨hh.1.symm,hh.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem sub_adj (h : Recorded d C) (k : C.Piece) (s : Trio) (x y : ↥(fiber k)) :
    (subGraph d C k s).Adj x y ↔
      ((x.val.val,y.val.val) ∈ (cut3 (room (graphInput G,d) (name d C k)) s).edges ∨
        (y.val.val,x.val.val) ∈ (cut3 (room (graphInput G,d) (name d C k)) s).edges) := by
  refine ⟨fun h => h.2,fun hh => ⟨?_,hh⟩⟩
  rintro rfl
  exact lt_irrefl _ ((in_room h k _ _).mp (List.mem_filter.mp (hh.elim id id)).1).1

theorem sub_le (h : Recorded d C) (k : C.Piece) (s : Trio) :
    subGraph d C k s ≤ Contraction.inside k := by
  intro x y hxy
  rcases (sub_adj h k s x y).mp hxy with hm|hm
  · exact ((in_room h k _ _).mp (List.mem_filter.mp hm).1).2.2.2
  exact ((in_room h k _ _).mp (List.mem_filter.mp hm).1).2.2.2.symm

theorem sub_inside (h : Recorded d C) (k : C.Piece) (s : Trio) :
    Inside G (fiber k) (cut3 (room (graphInput G,d) (name d C k)) s) := by
  have hr := room_inside h k
  exact ⟨⟨hr.wf.1,fun e he => hr.wf.2 e (List.mem_filter.mp he).1⟩,hr.bound,hr.sites,
    fun i j he => hr.host i j (List.mem_filter.mp he).1⟩

end Poly.Layout.Physical.Remote
