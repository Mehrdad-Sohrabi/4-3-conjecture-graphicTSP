import Poly.Obstruction
import Poly.MarkAdjacent
import Poly.WeaveActualCircle

/-! # Eliminating two-site, top circuit and adjacent pivot cases

The same member has to defeat every applicable local estimate. The
exception in the last theorem concerns a single recorded block and
allows a different member for each attempted root. -/
namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input Finset Gap Gap.Ear Gap.Contraction Gap.Ear.Wiring
open Poly.Layout Poly.Repair Dispatch Trim
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
    {X : Wiring C.packing G} {w : Solution} {r k : C.Piece} {v : Fin n}

def AdjacentPivot (X : Wiring C.packing G) (r k : C.Piece) :=
  k ≠ r ∧ C.Ordinary k ∧ ∃ L : X.Pivot k, C.packing.Adj (X.a L.e) (X.a L.d) ∧
    (Labelled.inc X.a X.b (X.a L.e) \ X.insideAt k (X.a L.e)).card = 1

def Outstanding (X : Wiring C.packing G) (r k : C.Piece) :=
  Mandate.Remaining X r k ∧ Difficult X r k ∧ ¬PairDue X r k ∧ ¬AdjacentPivot X r k ∧
    (k ≠ r → Mandate.HardCircle X k → ¬ X.OnlyOut k)

theorem individual (h : Recorded d C) (hw : Written d C X w) (hg : TwoConnected G)
    (hm : Normal X r) (hv : C.owner v = r) (ht : Leaves d C w r k) (ha : Mandate.Remaining X r k)
    (hn : ¬ Outstanding X r k) : Remainder d X r w v k (limit r k) := by
  by_cases hp : PairDue X r k
  · exact paid_pair h hw hm hg hv ht hp
  by_cases he : AdjacentPivot X r k
  · obtain ⟨hk,ho,L,hL,hs⟩ := he
    exact pivot_invoice h hw hm hg ho hk L hL hs (by simp [limit,hk])
  by_contra hh
  exact hn ⟨ha,hm.difficult hg h hw ht,hp,he,
    fun hk hc ho => hh (hard_circle_income h hw hm hg hv ht hk ho hc)⟩

def Unpaid (d : Record) (C : Cover G) (r : C.Piece) :=
  let w := layout (job d C r)
  ∃ X : Wiring C.packing G, Written d C X w ∧ Normal X r ∧
    Mandate.Balanced X ({r} : Finset C.Piece)ᶜ ∧ ¬PairBudget d X w r ∧
    ∃ k, Leaves d C w r k ∧ Outstanding X r k

theorem unpaid (h : Recorded d C) (hg : TwoConnected G) (hf : ¬ Funded C d)
    (r : C.Piece) : Unpaid d C r := by
  by_contra hn
  apply hf
  refine ⟨r,?_⟩
  intro w X hw hm hb hl v hv
  by_cases hp : PairBudget d X w r
  · obtain ⟨m,hp,hc⟩ := hp
    exact pooled_pairs h hw hm hg hv m hp hc
  refine ⟨limit r,?_,le_rfl⟩
  intro k hk
  exact individual h hw hg hm hv hk (hl k hk) fun hh => hn ⟨X,hw,hm,hb,hp,k,hk,hh⟩

end Poly.Layout.Physical
