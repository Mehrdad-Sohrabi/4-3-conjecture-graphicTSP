import Poly.AllOptions
import Poly.PatchedCore
import Poly.PruneLocalData
import Poly.TrimChoose

namespace Poly.Layout.Physical.Remote.All
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime Gap.Links Gap.Labelled Gap.Circle.Stem
open scoped Classical
open Poly.Weave

def drops (j : Job) (w : Solution) := (pruneEligible j w).flatMap (selection j w)

def computed (j : Job) (w : Solution) :=
  (List.range (order j.1.2)).map fun x =>
    row (tickets j w (leader j.1.2 x)) x

def merged (j : Job) (w : Solution) (T : Rows) :=
  distribute j.1.2 (pruneEligible j w) (computed j w) T

def catalog : Wide.Patched.Catalog := fun a =>
  if (pruneEligible a.1.1 a.1.2).contains a.2 then patches a.1.1 a.1.2 a.2 else []

theorem catalog_eq (j : Job) (w : Solution) (k : ℕ) :
    catalog ((j,w),k) = if k ∈ pruneEligible j w then patches j w k else [] := by
  simp only [catalog,List.contains_iff_mem]

end Poly.Layout.Physical.Remote.All
