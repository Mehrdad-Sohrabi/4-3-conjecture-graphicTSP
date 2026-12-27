import Poly.RemoteFixPulse

/-! # Joint parity and one-dimensional marginals of the two signals -/
namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical

open Poly.Kernel Gap.Labelled Gap.Circle.Stem
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r k : C.Piece}
    {v : Fin n} {S : List ℕ} {T : Rows} {P : Fin n → Finset X.Wire}
    {L : ∀ k, Option (X.Pivot k)}

variable {h : Recorded d C} {hw : Written d C X w}

variable {ho : Downward X} {hL : Oriented h hw r S L} {p : Coupling.Law (List Bool)}
    {Q : Rows} {l : X.Pivot k}

open Poly.Weave.Hybrid

theorem signals (hq : Outer.Requests (code ho hL) Q (req L P))
    (hz : Outer.Bundled (code ho hL) (req L P) p) (hl : L k = some l) :
    let f := fun i => pulse d (dropTable (job d C r) w) Q (name d C k) (state p i)
    (∀ c, Circle.Marginal (weight p) (fun i => f i c) (2/3)) ∧
    ∀ i, f i true = f i false ↔
      (encoding h hw).row p i l.d = l.incoming ((encoding h hw).row p i) := by
  intro f
  obtain ⟨a,ha,hh,hc,he⟩ := scan hq hz hl
  have h₁ (i) : f i true = (encoding h hw).row p i a := by
    dsimp only [f,pulse]
    rw [(hL.located hl).right,(hL.located hl).left,ha,slot_eq h hw (ho k) l a hh]
    rfl
  have h₂ (i) : f i false = flag (req L P (X.a a)) ((encoding h hw).row p i) := by
    dsimp only [f,pulse]
    rw [(hL.located hl).right,(hL.located hl).left,ha]
    exact read_pair hq hc p i
  constructor
  · intro c
    cases c
    · simp only [h₂]
      exact hz.frequencies _ (card_pos.mp (hc ▸ (by decide : 0 < 2)))
    simp only [h₁]
    exact (law hz).marginal a
  intro i
  rw [h₁,h₂]
  exact he i

end Poly.Layout.Physical.Remote
