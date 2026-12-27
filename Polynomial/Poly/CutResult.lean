import Poly.CutStrict
import Poly.CoupleSplice

/-! # Uniform two-factor decomposition with additive potential

The only input to the machine is the labelled cubic graph. Its certificate
uses no precomputed cuts or matching laws. In particular the same program
also handles graphs where all terminal pieces have order two.
-/
namespace Poly.Cut
open GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM
open Poly.Coupling Poly.Coupling.Source Poly.Coupling.Stack Poly.Coupling.Stack.Bits
variable {G : MGraph}

theorem hub_rule : HubRule := by
  intro G S b x h hs hn hx
  exact Source.hub_ok h hs hn hx

theorem splice_rule : SpliceRule := by
  intro G S x y h hs hx hy he hl
  exact Source.splice_ok h hs hx hy he hl

theorem induction_spec (h : Kernel G) :
    Induction G (program G) (largeCount (tree G)) :=
  assembled hub_rule splice_rule h _ le_rfl

theorem factors_spec (hw : G.WF) (hc : G.IsCubic) (hb : G.IsBridgeless) (hn : 2 ≤ G.card) :
    BitLaw (Source.evaluate G) G.edges.length ∧
    (∀ z ∈ (Source.evaluate G).cells, DegreeTwo G z.value) ∧
    (Source.evaluate G).cells.length ≤ leafRows (render (program G)) ∧
    2 * (largeCount (tree G):ℚ) ≤ potential G.card (Source.evaluate G) (cycles G) :=
  evaluate_spec hub_rule splice_rule ⟨hw,hc,from_bridgeless hb,hn⟩

theorem strict_credit {X : Finset ℕ} (h : Kernel G) (hx : Block G X) :
    2 ≤ potential G.card (Source.evaluate G) (cycles G) := by
  have hp : 1 ≤ largeCount (tree G) := positive h hx _ le_rfl
  have ht : (1:ℚ) ≤ largeCount (tree G) := by exact_mod_cast hp
  exact le_trans (by linarith) (evaluate_spec hub_rule splice_rule h).2.2.2

end Poly.Cut
