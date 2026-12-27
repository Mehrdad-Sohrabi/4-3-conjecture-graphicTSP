import Poly.SortedCases
import Poly.WeaveDue

/-! # A directed dictionary on the positions of the computed physical graph -/
namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Weave
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical

def height (d : Record) (w : Solution) (x : ℕ) := w.2.getD (leader d x) 0

def physicalRanks (d : Record) (w : Solution) := (List.range (order d)).map (height d w)

def directed (d : Record) (w : Solution) (z : Pair) :=
  if height d w z.1 < height d w z.2 then (z.2,z.1) else z

def outgoingEdges (p : Input) (w : Solution) :=
  (exterior p).filter fun z => w.1.contains z

def addresses (p : Input) (w : Solution) : Dictionary :=
  (outgoingEdges p w).map fun z => ((graph p w.1).edges.idxOf z, directed p.2 w z)

section
variable {α : Type} {e : α ↪ List Bool} {d : α → Record} {w : α → Solution} {i : α → ℕ}
  {z : α → Pair} {p : α → Input}

@[fun_prop] theorem height_time (hd : ComputableInPolyTime d e ERecord)
    (hw : ComputableInPolyTime w e ESol) (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => height (d x) (w x) (i x)) e encUnary := by
  unfold height
  have hl := hw.snd'
  unfold EL at hl
  fun_prop

theorem ranks_time (hd : ComputableInPolyTime d e ERecord)
    (hw : ComputableInPolyTime w e ESol) :
    ComputableInPolyTime (fun x => physicalRanks (d x) (w x)) e EL :=
  mapWithInput (f:=fun x => height (d x) (w x)) (range.comp (order' hd))
    (height_time (hd.comp (fst _ _)) (hw.comp (fst _ _)) (snd _ _))

@[fun_prop] theorem directed_time (hd : ComputableInPolyTime d e ERecord)
    (hw : ComputableInPolyTime w e ESol) (hz : ComputableInPolyTime z e EP) :
    ComputableInPolyTime (fun x => directed (d x) (w x) (z x)) e EP := by
  unfold directed EP
  fun_prop

theorem address_time : ComputableInPolyTime (fun a : Input × Solution => addresses a.1 a.2)
    EBookInput EDictionary := by
  have hp := fst EI ESol
  have hw := snd EI ESol
  have hz := exterior_time.comp hp
  have hv := hw.fst'
  have hd := hp.snd'
  have hg := graph_time.comp (hp.prod hv)
  have ho : ComputableInPolyTime (fun t : Input × Solution => outgoingEdges t.1 t.2) EBookInput EE := by
    refine filterWithInput (encA:=EP) (list:=fun t : Input × Solution => exterior t.1)
      (test:=fun t z => t.2.1.contains z) hz ?_
    have h1 := hv.comp (fst EBookInput EP)
    have h2 := snd EBookInput EP
    unfold EE EP at h1
    fun_prop
  refine mapWithInput (f:=fun t : Input × Solution => fun z : Pair =>
    ((graph t.1 t.2.1).edges.idxOf z,directed t.1.2 t.2 z)) ho ?_
  have ha := fst EBookInput EP
  have hb := snd EBookInput EP
  have hi : ComputableInPolyTime (fun x : (Input × Solution) × Pair =>
      (graph x.1.1 x.1.2.1).edges.idxOf x.2) (encPair EBookInput EP) encUnary := by
    have hx := GraphicTSP.Matching.edges' (hg.comp ha)
    simp only [Function.comp_def] at hx
    change ComputableInPolyTime _ _ (encList (encPair encUnary encUnary)) at hx
    fun_prop
  exact hi.prod (directed_time (hd.comp ha) (hw.comp ha) hb)

end

variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Trim.Record} {w : Solution} {r : C.Piece}

def Downward (X : Wiring C.packing G) := ∀ k, X.Down k

theorem down (hr : X.outs r = ∅) (ho : ∀ k, k ≠ r → X.Outlet k) : Downward X := by
  intro k
  by_cases h : k = r
  · subst k; exact X.closed_down _ hr
  exact (ho k h).1

theorem descends (ho : Downward X) (e : ↥X.labels) : X.level (X.stop e) < X.level (X.start e) :=
  ho (C.owner (X.start e)) (.inr e) (mem_fiber.mpr rfl)
    (mt mem_fiber.mp (X.unequal e).symm)

theorem height_eq (h : Recorded d C) (hw : Written d C X w) (i : Fin n) :
    height d w i.val = X.level i := by
  rw [height,← name_owner h,← hw.2]
  rfl

theorem ranks_eq (h : Recorded d C) (hw : Written d C X w) (i : Fin n) :
    (physicalRanks d w).getD i.val 0 = X.level i := by
  simp [physicalRanks,List.getD_eq_getElem?_getD,order_eq h,i.isLt,height_eq h hw]

theorem directed_eq (h : Recorded d C) (hw : Written d C X w) (ho : Downward X) (e : ↥X.labels) :
    directed d w (code e.val) = ((X.start e).val,(X.stop e).val) := by
  rw [← outside (X:=X) e,serial]
  change directed d w (sorted (X.start e).val (X.stop e).val) = _
  have hd := descends ho e
  unfold sorted
  split <;> simp [directed,height_eq h hw,hd,hd.not_gt]

end Poly.Layout.Physical
