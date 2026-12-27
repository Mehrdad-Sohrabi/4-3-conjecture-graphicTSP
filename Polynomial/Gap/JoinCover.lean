import Gap.JoinResidual

/-! # Explicit sufficient conditions for the unrestricted graphic bound -/
noncomputable section
namespace Gap
open Finset Ear Ear.Wiring Links Contraction
open scoped Classical

def AugmentedLayout : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (C : Cover G),
    TwoConnected G → 3 ≤ Fintype.card V → ∀ r : C.Piece,
      ∃ X : Wiring C.packing G, X.outs r = ∅ ∧ X.ForestActive ∧ (∀ k, X.LinkedExits k) ∧
        ∃ S ⊆ ({r} : Finset C.Piece)ᶜ, X.Paid S ∧ ∀ k ∉ S, k ≠ r → X.Admissible k

def TwoCubicPrice : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {C : Cover G}
    (X : Wiring C.packing G) (k : C.Piece), X.CubicRule k

def ProtectedPrice : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {C : Cover G}
    (X : Wiring C.packing G) (k : C.Piece), X.ForestActive → X.LinkedExits k →
      X.ProtectedTriple k → X.MixRate k ∅ (base k + 2 * C.allowance k)

theorem rounding_of_prices (ha : AugmentedLayout) (hc : TwoCubicPrice) (ht : ProtectedPrice) :
    CoverRounding := by
  intro V _ _ G hn hg C
  have hn' : 3 ≤ Fintype.card V := by omega
  obtain ⟨v⟩ := (hg.connected hn').nonempty
  obtain ⟨X,h₀,hf,hl,S,hs,hp,hh⟩ := ha C hg hn' (C.owner v)
  exact local_to_global hg h₀ hf hl hs hp hh (hc X) (fun k => ht X k hf (hl k))

theorem ratio_of_prices (ha : AugmentedLayout) (hc : TwoCubicPrice) (ht : ProtectedPrice) :
    integralityRatio (fun _ => True) = 4 / 3 :=
  ratio_of_rounding (rounding_of_prices ha hc ht)

end Gap
