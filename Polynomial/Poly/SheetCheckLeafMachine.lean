import Poly.SheetCheckResult
import Poly.QuietLeaf

namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical
open Poly.Weave
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r k : C.Piece}
    {v : Fin n} {S : Finset ↥(fiber k)} {T : Rows} {P : Fin n → Finset X.Wire}
    {L : ∀ k, Option (X.Pivot k)}
variable {h : Recorded d C} {hw : Written d C X w} {D : List ℕ}

namespace Check.Leaf

def sites (H : MGraph) (S : List ℕ) (R : Rows) (u : Sheet) (x y : ℕ) :=
  x != y && u.1.1.contains x && u.1.1.contains y &&
    side u.1.1 x (H.endsN u.1.2.1) && side u.1.1 y (H.endsN u.1.2.2) &&
    H.verts.all fun i => !(u.1.1.contains i) || (S.contains i && (i == y || (row R i).isEmpty))

def limits (H : MGraph) (S D : List ℕ) (R : Rows) (u : Sheet) (x y : ℕ) :=
  edges H S D u && sites H S R u x y

def scan (f : MatrixTest) (d : Record) (H : MGraph) (S D : List ℕ) (R : Rows) (u : Sheet) :=
  H.verts.any fun x => H.verts.any fun y =>
    limits H S D R u x y && f d u x y

def checkedBy (f : MatrixTest) (j : Job) (w : Solution) (i : ℕ) (D : List ℕ) (u : Sheet) :=
  scan f j.1.2 (graph j.1 w.1) (row (fibers j.1.2) i) D (innerGates (j.1,w)) u

section
variable {α : Type} {e : α ↪ List Bool} {H : α → MGraph} {V L : α → List ℕ}
  {R : α → Rows} {u : α → Sheet} {x y : α → ℕ} {d : α → Record}
  {f : MatrixTest} {j : α → Job} {W : α → Solution}

@[fun_prop] theorem sites_time (hH : ComputableInPolyTime H e encMGraph)
    (hv : ComputableInPolyTime V e EL) (hr : ComputableInPolyTime R e ER)
    (hu : ComputableInPolyTime u e ESheet) (hx : ComputableInPolyTime x e encUnary)
    (hy : ComputableInPolyTime y e encUnary) :
    ComputableInPolyTime (fun a => sites (H a) (V a) (R a) (u a) (x a) (y a)) e encBool := by
  unfold sites side MGraph.endsN
  unfold ESheet EL at *
  polytime

@[fun_prop] theorem limits_time (hH : ComputableInPolyTime H e encMGraph)
    (hv : ComputableInPolyTime V e EL) (hl : ComputableInPolyTime L e EL)
    (hr : ComputableInPolyTime R e ER) (hu : ComputableInPolyTime u e ESheet)
    (hx : ComputableInPolyTime x e encUnary) (hy : ComputableInPolyTime y e encUnary) :
    ComputableInPolyTime (fun a => limits (H a) (V a) (L a) (R a) (u a) (x a) (y a)) e encBool :=
  bool_and' (edges_time hH hv hl hu) (sites_time hH hv hr hu hx hy)

theorem scan_time (hf : MatrixTime f) (hd : ComputableInPolyTime d e ERecord)
    (hH : ComputableInPolyTime H e encMGraph)
    (hv : ComputableInPolyTime V e EL) (hl : ComputableInPolyTime L e EL)
    (hr : ComputableInPolyTime R e ER) (hu : ComputableInPolyTime u e ESheet) :
    ComputableInPolyTime (fun a => scan f (d a) (H a) (V a) (L a) (R a) (u a)) e encBool := by
  have h := fst e encUnary
  have a := fst (encPair e encUnary) encUnary
  have b := snd (encPair e encUnary) encUnary
  have g := GraphicTSP.Matching.verts' hH
  apply anyWithInput g
  apply anyWithInput (g.comp h)
  exact bool_and' (limits_time (hH.comp a.fst') (hv.comp a.fst') (hl.comp a.fst') (hr.comp a.fst')
    (hu.comp a.fst') a.snd' b) (hf.comp (((hd.prod hu).comp a.fst').prod (a.snd'.prod b)))

theorem checkedBy_time (hf : MatrixTime f) (hj : ComputableInPolyTime j e EJob)
    (hw : ComputableInPolyTime W e ESol) (hi : ComputableInPolyTime x e encUnary)
    (hl : ComputableInPolyTime L e EL) (hu : ComputableInPolyTime u e ESheet) :
    ComputableInPolyTime (fun a => checkedBy f (j a) (W a) (x a) (L a) (u a)) e encBool :=
  scan_time hf hj.fst'.snd' (graph_time.comp (hj.fst'.prod hw.fst'))
    (row_time (fibers_time.comp hj.fst'.snd') hi) hl (innerGates_time.comp (hj.fst'.prod hw)) hu

end
end Check.Leaf
def checkedLeaf (j : Job) (w : Solution) (i : ℕ) (D : List ℕ) (u : Sheet) :=
  Check.Leaf.checkedBy checkedMatrix j w i D u

theorem checkedLeaf_time {α : Type} {e : α ↪ List Bool} {j : α → Job} {W : α → Solution}
    {i : α → ℕ} {L : α → List ℕ} {u : α → Sheet}
    (hj : ComputableInPolyTime j e EJob) (hw : ComputableInPolyTime W e ESol)
    (hi : ComputableInPolyTime i e encUnary) (hl : ComputableInPolyTime L e EL)
    (hu : ComputableInPolyTime u e ESheet) :
    ComputableInPolyTime (fun a => checkedLeaf (j a) (W a) (i a) (L a) (u a)) e encBool := by
  have hm : Check.MatrixTime checkedMatrix :=
    checkedMatrix_time (fst (encPair ERecord ESheet) EP).fst' (fst _ _).snd'
      (snd (encPair ERecord ESheet) EP).fst' (snd (encPair ERecord ESheet) EP).snd'
  exact Check.Leaf.checkedBy_time hm hj hw hi hl hu

end Poly.Layout.Physical.Remote
