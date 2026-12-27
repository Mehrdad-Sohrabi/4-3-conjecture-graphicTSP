import Poly.RedShape
import Poly.CutStrict

/-! # A bounded menu for two distinct marked rings
Tests are performed on the two possible orders of the ports and the two
possible deleted red incidences at each port. A successful cut test works
for every valid chain representation of the surviving labelled graph.
Otherwise three ordinary path searches suffice. -/
namespace Poly.Red
open Gap Gap.Adaptive Gap.Labelled Gap.Terminal Gap.Source Gap.Source.Chains
open Gap.Slots Gap.Shore Gap.Lines Finset
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G F H : SimpleGraph V}
    {p a x y i j b c : V} {C : Finset V}

def Easy (G F : SimpleGraph V) (p a : V) : Prop :=
  ∃ (x y : V) (H : SimpleGraph V), F.Adj p x ∧ F.Adj a y ∧ Gap.Adaptive.Trim G H p a x y ∧
    ∀ (E : Type) [Fintype E] (P : Chains H (Core H p a) E), ∃ X, Cut.Block P.closed.graph X

def Shape (G F : SimpleGraph V) (p a : V) : Prop :=
  ∃ (x b y c : V) (P : G.Walk p a) (Q : G.Walk x y) (R : G.Walk b c),
    Prism.Frame P Q R ∧ (P.support ++ Q.support ++ R.support).Nodup ∧
    (∀ i, i ∈ P.support ↔ (G \ F).Reachable p i) ∧
    (∀ i, i ∈ Q.support ↔ (G \ F).Reachable x i) ∧
    (∀ i, i ∈ R.support ↔ (G \ F).Reachable b i)

theorem unique (s : Gap.Adaptive.Trim G H p a x y)
    {K : SimpleGraph V} (t : Gap.Adaptive.Trim G K p a x y) : H = K :=
  SimpleGraph.ext (funext fun i => funext fun j => propext ((s.edges i j).trans (t.edges i j).symm))

theorem trial_count (h : TwoRings G p a C F) :
    ((neigh F p) ×ˢ (neigh F a)).card = 4 := by
  rw [card_product,h.two _ h.pc,h.two _ h.ac]

theorem no_easy (h : ¬ Easy G F p a) (hx : F.Adj p x) (hy : F.Adj a y)
    (t : Gap.Adaptive.Trim G H p a x y) :
    ∃ (E : Type) (_ : Fintype E) (P : Chains H (Core H p a) E), ¬ ∃ X, Cut.Block P.closed.graph X := by
  by_contra! hh
  exact h ⟨x,y,H,hx,hy,t,fun E inst P => hh E inst P⟩

theorem Shape.strict (h : Shape G F p a) :
    ∃ m n, Tour G m ∧ OpenTour G p a n ∧
      Gap.length m + 2 * Gap.length n ≤ 4 * (Fintype.card V : ℝ) - 7 := by
  obtain ⟨_,_,_,_,_,_,_,frame,nd,_⟩ := h
  exact Prism.strict frame nd

end Poly.Red
