import Poly.DispatchTheorem
import Poly.SortedBound
import Poly.OuterDirectAffordable

/-! # Compiling direct price tables on the computed layout

All input members are tried as roots. The machine can also run several
tables per root. The proof needs a successful price at only one of them. -/
namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Gap.Missing Gap.Accounts Poly.Outer.Direct Poly.Layout Poly.Repair Dispatch
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical

abbrev Book := Input × Solution → Outer.Table
abbrev EBookInput := encPair EI ESol

def script (f : Book) (p : Input) (w : Solution) : Script :=
  ((graph p w.1,f (p,w)),circuits p.2)

def scripts (f : Book) (p : Input) : List Script :=
  (pieces p.2).map fun k => script f p (layout (p,k))

def candidates (f : Book) := Outer.Direct.choices (plans (scripts f))

variable {f : Book} {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Trim.Record} {w : Solution}

theorem script_time (hf : ComputableInPolyTime f EBookInput Outer.encTable) :
    ComputableInPolyTime (fun z : Input × Solution => script f z.1 z.2) EBookInput encScript := by
  have ha := fst EI ESol
  have hb := snd EI ESol
  exact ((graph_time.comp (ha.prod hb.fst')).prod hf).prod (circuits_time.comp ha.snd')

theorem scripts_time (hf : ComputableInPolyTime f EBookInput Outer.encTable) :
    ComputableInPolyTime (scripts f) EI (encList encScript) :=
  mapWithInput (f:=fun p k => script f p (layout (p,k)))
    (pieces_time (snd _ _)) ((script_time hf).comp ((fst EI encUnary).prod layout_time))

theorem candidates_time (hf : ComputableInPolyTime f EBookInput Outer.encTable) :
    ComputableInPolyTime (candidates f) EI encMasks :=
  choices_time (plans_time (scripts_time hf))

def Circles (C : Cover G) :=
  ∀ k : C.Piece, (∃ i, fiber k = {i}) ∨
    (∀ i ∈ fiber k, (Slots.neigh (Contraction.core C.packing) i).card = 2) ∧ 4 ≤ (fiber k).card

def Service (X : Wiring C.packing G) (v : Fin n) (P : Fin n → Finset X.Wire) :=
  (∑ k, units X P k {v}) + 2 ≤ 2 * Fintype.card C.Piece + C.defect

theorem candidate (h : Trim.Recorded d C) {r : C.Piece}
    (hw : w = layout (job d C r))
    (ha : Bounds C (switched (ofSimpleGraph G) (compile d (script f (graphInput G,d) w)))) :
    Bounds C (candidates f (graphInput G,d)) := by
  subst w
  refine more ha ?_
  intro y hy
  unfold candidates Outer.Direct.choices
  simp only [mgraphOfInput_graphInput]
  exact List.mem_flatMap.mpr ⟨_,List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨_,name_mem h r,rfl⟩,rfl⟩,hy⟩

end Poly.Layout.Physical
