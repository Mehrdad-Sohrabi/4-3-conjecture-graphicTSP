import Poly.SortedTrials
import Poly.SortedHybrid

/-! # Checking a discount on actual terminal offers

A row score is twice the number of traversals. All probabilities have
a common binary denominator, so a single integer comparison detects a
one-unit saving in three times expected length. -/
namespace Poly.Layout.Physical.Loans
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Outer.Direct Poly.Layout Poly.Repair Dispatch Trim
open Turing.MultiTapeTM ComputableInPolyTime
open Poly.Weave Poly.Weave.Hybrid Poly.Kernel Poly.Coupling.Machine
open scoped Classical

abbrev Account := (Job × Solution) × Coupling.Law (List Bool)
abbrev EA := encPair (encPair EJob ESol) (encLaw EB)
abbrev Question := Account × ℕ
abbrev EQ := encPair EA encUnary
abbrev Probe := Question × List Bool
abbrev EPb := encPair EQ EB

def context (x : Question) (b : List Bool) : Context :=
  (hostRows x.1.1.1.1.1,shared x.1.1.1 x.1.1.2 b)
def menu (x : Question) (b : List Bool) :=
  offer (order x.1.1.1.1.2) (context x b).2 (station x.1.1.1.1 x.1.1.2 x.2)
def usable (x : Question) (b : List Bool) :=
  (menu x b).2.any (valid (context x b,(menu x b).1))
def amount (x : Question) (b : List Bool) :=
  Weave.score (order x.1.1.1.1.2) (best (context x b) (menu x b))
def size (x : Question) := (vertices x.1.1.1.1.2 x.2).length

def cheap (x : Question) : Bool :=
  (x.1.2.cells.all fun z => usable x z.value) &&
    decide (3 * Coupling.score (amount x) x.1.2.cells + 2 * x.1.2.den ≤
      8 * size x * x.1.2.den)

end Poly.Layout.Physical.Loans
