import Poly.PivotRunShield

namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Poly.Repair Dispatch Trim Poly.Weave Poly.Kernel Poly.Weave.Hybrid
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
  {X : Wiring C.packing G} {w : Solution} {r k : C.Piece} {v : Fin n}
  {P : Fin n → Finset X.Wire} {l : Coupling.Law (List Bool)}
  {a b c : ↥(fiber k)}

open Gap.Ear.Wiring


/-- Any unpaid ordinary pivot at or above the base price must have at
least two incoming wires and no three-cut containing both exits. -/
def PivotFailure (X : Wiring C.packing G) (r k : C.Piece) :=
  PriceFailure X r k ∧
    (C.Ordinary k → k ≠ r → X.Pivot k → base k ≤ Mandate.rate X k →
      ¬ ThreeExitCut X k ∧ 2 ≤ (Entering X k).card)

theorem price_without_pivot (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (hv : C.owner v = r) (hz : Outer.Bundled (encoding h hw) P l)
    (hi : ∀ y ∈ fiber k, P y = X.requestAt k y)
    (ha : Mandate.Remaining X r k) (hn : ¬ PivotFailure X r k) :
    InnerEarns d X w v l k (Loans.invoice X r k) := by
  by_contra hbad
  apply hn
  refine ⟨Classical.byContradiction (fun hnot =>
    hbad (price_without_gap h hw hm hv hz hi ha hnot)),?_⟩
  intro ord hk L hb
  have hx : ¬ ThreeExitCut X k := fun ht =>
    hbad (InnerEarns.mono (pivot_cut h hw hm hz hi hk ord L ht)
      (hb.trans (Loans.ordinary_floor hk ord)))
  exact ⟨hx,le_of_not_gt (fun hlt => hx (cut_of_single L (by omega)))⟩

def FinalInnerFailure (d : Record) (X : Wiring C.packing G) (w : Solution) (r k : C.Piece) :=
  (Leaves d C w r k ∧ PivotFailure X r k) ∨ Rebated d X w r k

theorem pivot_clear (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (hv : C.owner v = r) (hz : Outer.Bundled (encoding h hw) P
      (Outer.joint (alternate (job d C r) w).1))
    (hi : ∀ k, Leaves d C w r k → ∀ y ∈ fiber k, P y = X.requestAt k y)
    (ha : ∀ k, Leaves d C w r k → Mandate.Remaining X r k)
    (hs : ∀ k, ¬ FinalInnerFailure d X w r k) : Loans.InteriorCosts d X w r v := by
  constructor
  · intro k hk
    exact price_without_pivot h hw hm hv hz (hi k hk) (ha k hk)
      (fun hf => hs k (.inl ⟨hk,hf⟩))
  intro k hk
  have hc : Mandate.ClosedSite X k (base k - 1) := by
    by_contra h'
    apply hs k
    refine .inr ⟨hk,h',?_⟩
    rcases hk.2.2.2.2 with ht|ht|ht
    · exact .inl ht
    · exact .inr ht
    exact (h' ht).elim
  exact closed_rows h hw (down hm.1 hm.2.1) hz (hm.2.1 k hk.2.1) hk.2.2.1 hc

def PivotBlocker (d : Record) (C : Cover G) (r : C.Piece) :=
  let w := layout (job d C r)
  ∃ X : Wiring C.packing G, Written d C X w ∧ Normal X r ∧
    Mandate.Balanced X ({r} : Finset C.Piece)ᶜ ∧ ¬ InternalPool d X w r ∧
    ∃ k, FinalInnerFailure d X w r k


theorem pivot_blocked_at (hf : ¬ Transfers.InBudget C d) (r : C.Piece) : PivotBlocker d C r := by
  by_contra hs
  have hx : ¬ InteriorPaid C d := fun hh => hf (.inl (.inr hh))
  have hu : ¬ InnerLoansPaid C d := fun hh => hf (.inr (.inr hh))
  apply hu
  refine ⟨r,?_⟩
  intro j w l h' X hw hm hb ha v hv Q hz hi
  by_cases ht : InternalPool d X w r
  · exfalso
    apply hx
    refine ⟨r,?_⟩
    intro j' w' l' h Y hy hm' hb' _ v' hv' Q' hz' hi'
    have he : X = Y := written_unique hw hy
    subst Y
    exact internal_pool_rows h hy hm' hv' hz' hi' ht
  exact pivot_clear h' hw hm hv hz hi ha fun k hk =>
    hs ⟨X,hw,hm,hb,ht,k,hk⟩

/-- Each witness concerns the very same wiring determined by the output.
The physical member may differ between the two gate tables. -/
def PivotSimultaneous (d : Record) (C : Cover G) (r : C.Piece) :=
  let w := layout (job d C r)
  ∃ X : Wiring C.packing G, Written d C X w ∧ Normal X r ∧
    Mandate.Balanced X ({r} : Finset C.Piece)ᶜ ∧
    ¬InternalPool d X w r ∧ ¬PairBudget d X w r ∧
    (∃ k, Leaves d C w r k ∧ ForcedMember X r k) ∧ ∃ k, FinalInnerFailure d X w r k

theorem pivot_simultaneous (hf : ¬ Transfers.InBudget C d) (hu : Unpaid d C r) :
    PivotSimultaneous d C r := by
  obtain ⟨X,hx,hm,hb,hi,hh⟩ := pivot_blocked_at hf r
  obtain ⟨Y,hy,_,_,hp,hk⟩ := forced_root hu
  have he := written_unique hx hy
  subst Y
  exact ⟨X,hx,hm,hb,hi,hp,hk,hh⟩

end Poly.Layout.Physical
