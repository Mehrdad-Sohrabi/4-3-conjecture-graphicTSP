import Poly.Combined
import Poly.WeaveActual

/-! # A sufficient graph condition and a necessary obstruction for every bad root

The arithmetic test is entirely local. It asks for no probability
distribution, cost matrix, machine or trajectory. -/
namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Poly.Repair Dispatch Trim
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
  {X : Wiring C.packing G} {w : Solution} {r : C.Piece}

def PairBudget (d : Record) (X : Wiring C.packing G) (w : Solution) (r : C.Piece) :=
  ∃ m : C.Piece → ℕ, (∀ k, Leaves d C w r k → PairLevel X k (m k)) ∧
    ∑ k ∈ univ.filter (Leaves d C w r), demand X r k ≤
      ∑ k ∈ univ.filter (Leaves d C w r), (C.allowance k + m k)

def Classified (C : Cover G) (d : Record) :=
  ∃ r : C.Piece, let w := layout (job d C r)
  ∀ X : Wiring C.packing G, Written d C X w → Normal X r →
    Mandate.Balanced X ({r} : Finset C.Piece)ᶜ →
    (∀ k, Leaves d C w r k → Mandate.Remaining X r k) →
    PairBudget d X w r ∨ ∀ k, Leaves d C w r k → PairDue X r k

theorem Funded.of_classified (h : Recorded d C) (hg : TwoConnected G)
    (hc : Classified C d) : Funded C d := by
  obtain ⟨r,hr⟩ := hc
  refine ⟨r,?_⟩
  intro w X hw hm hb hl v hv
  rcases hr X hw hm hb hl with ⟨m,hs,ht⟩|hs
  · exact pooled_pairs h hw hm hg hv m hs ht
  exact pair_funding h hw hm hg hv hs

def Obstruction (d : Record) (C : Cover G) (r : C.Piece) :=
  let w := layout (job d C r)
  ∃ X : Wiring C.packing G, Written d C X w ∧ Normal X r ∧
    Mandate.Balanced X ({r} : Finset C.Piece)ᶜ ∧
    ¬PairBudget d X w r ∧
    ∃ k, Leaves d C w r k ∧ Mandate.Remaining X r k ∧ Difficult X r k ∧ ¬PairDue X r k

theorem every_root (h : Recorded d C) (hg : TwoConnected G) (hf : ¬Funded C d) (r : C.Piece) :
    Obstruction d C r := by
  have hc : ¬Classified C d := fun hh => hf (.of_classified h hg hh)
  by_contra hn
  apply hc
  refine ⟨r,?_⟩
  intro w X hw hm hb hl
  by_cases hp : PairBudget d X w r
  · exact .inl hp
  right
  intro k hk
  by_contra hd
  exact hn ⟨X,hw,hm,hb,hp,k,hk,hl k hk,hm.difficult hg h hw hk,hd⟩

end Poly.Layout.Physical
