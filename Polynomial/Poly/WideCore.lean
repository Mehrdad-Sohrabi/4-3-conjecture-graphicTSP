import Poly.WeaveHybrid
import Poly.WeaveRuntime

/-! # Mixed rounding with an arbitrary polynomial station and a supplied law -/
namespace Poly.Weave.Wide
open Poly.Block Poly.Block.Matrix Poly.Repair Poly.Trim Poly.Layout GraphicTSP GraphicTSP.Input
open GraphicTSP.Search GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Gap Gap.Ear Gap.Contraction Finset
open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {n : ℕ} {G : SimpleGraph (Fin n)} {d : Record} {C : Cover G}
  {k r : C.Piece} {X : Wiring C.packing G} {w : Layout.Dispatch.Solution}
open Poly.Layout.Physical Poly.Layout.Dispatch Poly.Outer.Direct Poly.Kernel
open Gap.Labelled Gap.Assembly Gap.Accounts


abbrev Law := Coupling.Law (List Bool)
abbrev ELaw := Coupling.Machine.encLaw Program.EB
abbrev Task := (((Job × Solution) × Law) × List ℕ) × List ℕ
abbrev ETask := encPair (encPair (encPair (encPair EJob ESol) ELaw) EL) EL

def entry (f : Desk → Station) (j : Job) (w : Solution) (s : Script) (tags : List ℕ) (x : List Bool) (k : ℕ) :=
  let p := j.1
  if tags.contains k then
    best (hostRows p.1,Hybrid.shared j w x)
      (offer (order p.2) (Hybrid.shared j w x) (f ((p,w),k)))
  else
    Hybrid.copies p.2 w s.1.1 (change s.1.1 (compile p.2 s).2 x) k

def output (f : Desk → Station) (j : Job) (w : Solution) (s : Script) (tags : List ℕ) (x : List Bool) :=
  extract (mgraphOfInput j.1.1) (Hybrid.merge j.1.2 (entry f j w s tags x))


def task (j : Job) (w : Solution) (U tags : List ℕ) : Hybrid.Task :=
  ((j,w),((graph j.1 w.1,[]),U),tags)

def run (f : Desk → Station) (j : Job) (w : Solution) (l : Law) (U tags : List ℕ) : Masks :=
  l.cells.map fun y => output f j w ((graph j.1 w.1,[]),U) tags y.value

end Poly.Weave.Wide
