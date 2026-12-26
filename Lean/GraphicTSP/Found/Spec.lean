module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
-- Modified from BSS Spec.lean to supply the parity lemma import.
public import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
public import GraphicTSP.Found.Encodings
public import GraphicTSP.Found.Graph.EulerWalk
public import GraphicTSP.Found.Graph.Forest
public import GraphicTSP.Found.Graph.EvenCover
public import GraphicTSP.Found.Matching.Cert
-- Modified from BSS Spec.lean. Retain the graph and two-thirds statements only.
@[expose] public section
namespace GraphicTSP
namespace MGraph
variable (G : MGraph)
/-- Every edge lies on a cycle: deleting it leaves its ends linked. Unlike `IsBridgeless`, this
does not ask for connectivity (a graph whose components are bridgeless). -/
def NoBridge : Prop :=
  ∀ f : G.Edge, G.Linked (fun e ↦ e ≠ f) (G.ends f).1 (G.ends f).2
/-! ### Even edge sets and weights -/

/-- `C` is an **even** edge set: every vertex has even degree in `C`. -/
def IsEvenSet (C : G.Edge → Bool) : Prop := ∀ v ∈ G.verts, Even (G.degOf (G.ind C) v)

/-- `C` is even and has degree exactly two at every vertex of `D`. -/
def EvenOn (D : List ℕ) (C : G.Edge → Bool) : Prop :=
  G.IsEvenSet C ∧ ∀ v ∈ D, G.degOf (G.ind C) v = 2

/-- The weight of the edge set `C` under the weights `w`. -/
def wsum (w : G.Edge → ℚ) (C : G.Edge → Bool) : ℚ := ∑ e, if C e then w e else 0

end MGraph
/-! ### The 2/3 theorem (Theorem 2.13) -/

/-- **The 2/3 theorem in min form** (Theorem 2.13), with the corollaries the parts use. In a
well-formed multigraph without bridges, for rational weights `w` (any sign) and a set `D` of
vertices of degree three:
* some even edge set with degree two on `D` weighs at most `2/3` of all edges;
* for every edge `f`, some such sets `C₀ ∌ f` and `C₁ ∋ f` have `w(C₀) + 2 w(C₁) ≤ 2 w(E)`
  (the fixed-bit two-state inequality, Theorem 2.13(b)).
Loops are not edges of an `MGraph`; where loops occur, a loop is taken iff its weight is negative,
which keeps both bounds. -/
def TwoThirdsSpec : Prop :=
  ∀ (G : MGraph) (w : G.Edge → ℚ) (D : List ℕ), G.WF → G.NoBridge → (∀ v ∈ D, G.deg v = 3) →
    (∃ C, G.EvenOn D C ∧ 3 * G.wsum w C ≤ 2 * G.wsum w (fun _ ↦ true)) ∧
      ∀ f : G.Edge, ∃ C₀ C₁, G.EvenOn D C₀ ∧ G.EvenOn D C₁ ∧ C₀ f = false ∧ C₁ f = true ∧
        G.wsum w C₀ + 2 * G.wsum w C₁ ≤ 2 * G.wsum w (fun _ ↦ true)
end GraphicTSP
