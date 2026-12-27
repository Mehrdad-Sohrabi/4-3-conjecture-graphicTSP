import Poly.QuietRank
import Poly.TrimChoose
import Gap.SourceCollapse

/-! # Enumerating orders of the components followed by the ordinary departure -/
namespace Poly.Layout.Mandate.Staged
open Trim Gap Gap.Contraction Gap.Links GraphicTSP GraphicTSP.PolyTime Finset
open Turing.MultiTapeTM ComputableInPolyTime Gap.Missing Gap.Labelled Gap.Circle.Stem
open Poly.Weave
open scoped Classical


open Poly.Layout.Physical.Remote

abbrev Quadruple := ℕ × ℕ × ℕ × ℕ
abbrev EQuadruple := encPair encUnary (encPair encUnary (encPair encUnary encUnary))

def stages (s : List ℕ) : List Quadruple :=
  s.flatMap fun i => (Weave.trials s).map fun t => (i,t)

theorem stages_time : ComputableInPolyTime stages EL (encList EQuadruple) := by
  have h : ComputableInPolyTime id EL EL := id'
  refine flatMapWithInput (f:=fun s i => (Weave.trials s).map fun t => (i,t)) h ?_
  refine mapWithInput (f:=fun z t => (z.2,t)) (Weave.trials_time.comp (fst EL encUnary)) ?_
  exact (fst _ _).snd'.prod (snd _ _)

def score (N : ℕ) (R : Rows) (s : List ℕ) (p q c x i : ℕ) : ℕ :=
  if x == q then Bipolar.rank ((R,p,c),s) i
  else if (cluster R s p q c).contains i then
    s.length + 1 + clusterRank N R s p q c i
  else if (cluster R s p q x).contains i then
    s.length + 1 + (N+2) + clusterRank N R s p q x i
  else Bipolar.rank ((R,p,q),s) i

def weight (G : MGraph) (s : List ℕ) (z : Quadruple) (i : ℕ) : ℕ :=
  score G.verts.length (adjacency G) s z.1 z.2.1 z.2.2.1 z.2.2.2 i

def goes (p : Mandate.Input) (z : Quadruple) (v i : ℕ) :=
  if p.2.1.contains i then
    decide (weight p.1.1 p.2.1 z i < weight p.1.1 p.2.1 z v)
  else decide (p.1.2.getD i 0 < p.1.2.getD v 0)

def exitsAt (p : Mandate.Input) (z : Quadruple) (v : ℕ) :=
  (Outer.indices p.1.1).filter fun e =>
    touches p.1.1 v e && goes p z v (away p.1.1 v e)

def amount (p : Mandate.Input) (z : Quadruple) (v : ℕ) :=
  let u := exitsAt p z v
  u.length + if u.isEmpty || !(choose p.1.1 v u).isEmpty then 0 else 1

def total (p : Mandate.Input) (z : Quadruple) := (p.2.1.map (amount p z)).sum

def usable (p : Mandate.Input) (z : Quadruple) :=
  p.2.1.all fun i => !(exitsAt p z i).isEmpty &&
    p.2.1.all fun j => (i == j || weight p.1.1 p.2.1 z i != weight p.1.1 p.2.1 z j)

def offers (p : Mandate.Input) (c : ℕ) :=
  (stages p.2.1).filter fun z => usable p z && decide (total p z ≤ 2 * p.2.1.length + c)

def picked (p : Mandate.Input) (c : ℕ) : Quadruple := (offers p c).headD (0,0,0,0)

def choices (p : Mandate.Input) (c : ℕ) : Rows :=
  (List.range p.1.1.verts.length).map (exitsAt p (picked p c))

end Poly.Layout.Mandate.Staged
