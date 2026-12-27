import Poly.WeaveTrials
import Poly.WeaveMask

/-! # Mixed rounding with one law for all members

A trial names the terminal members, the ordinary circuits and the outer
bundles. At a terminal member the algorithm solves its own finite search,
at every other member it reads only the direct parity. The cost and the
witness matrices for the direct members are never read by this program.
-/
namespace Poly.Weave.Hybrid
open Poly.Block Poly.Block.Matrix Poly.Repair Poly.Trim Poly.Layout GraphicTSP GraphicTSP.Input
open GraphicTSP.Search GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Gap Gap.Ear Gap.Contraction Finset
open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {n : ℕ} {G : SimpleGraph (Fin n)} {d : Record} {C : Cover G}
  {k r : C.Piece} {X : Wiring C.packing G} {w : Layout.Dispatch.Solution}
open Poly.Layout.Physical Poly.Layout.Dispatch Poly.Outer.Direct Poly.Kernel
open Gap.Labelled Gap.Assembly Gap.Accounts

abbrev Task := (Job × Solution) × Script × List ℕ
abbrev ETask := encPair (encPair EJob ESol) (encPair encScript EL)
abbrev EB := Program.EB

def shared (j : Job) (w : Solution) (x : List Bool) : Common :=
  (j.2,physicalRanks j.1.2 w,pickBorder (addresses j.1 w) x)

def entry (j : Job) (w : Solution) (s : Script) (tags : List ℕ) (x : List Bool) (k : ℕ) :=
  let p := j.1
  if tags.contains k then
    best (hostRows p.1,shared j w x)
      (offer (order p.2) (shared j w x) (station p w k))
  else
    copies p.2 w s.1.1 (change s.1.1 (compile p.2 s).2 x) k

def output (j : Job) (w : Solution) (s : Script) (tags : List ℕ) (x : List Bool) :=
  extract (mgraphOfInput j.1.1) (merge j.1.2 (entry j w s tags x))

def run (j : Job) (w : Solution) (s : Script) (tags : List ℕ) : Masks :=
  (Outer.joint s.1).cells.map fun y => output j w s tags y.value

theorem shared_time : ComputableInPolyTime
    (fun z : (Job × Solution) × List Bool => shared z.1.1 z.1.2 z.2)
    (encPair (encPair EJob ESol) EB) ECommon := by
  have hj := (fst (encPair EJob ESol) EB).fst'
  have hw := (fst (encPair EJob ESol) EB).snd'
  have hl := address_time.comp (hj.fst'.prod hw)
  exact hj.snd'.prod ((ranks_time hj.fst'.snd' hw).prod (pickBorder_time.comp (hl.prod (snd _ _))))

end Poly.Weave.Hybrid
