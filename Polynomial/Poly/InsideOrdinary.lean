import Poly.InsideRings
import Poly.InsideTrio
import Poly.InsideClosed
import Poly.LoansFrontier

namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Poly.Repair Dispatch Trim Poly.Weave Poly.Kernel Poly.Weave.Hybrid
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
  {X : Wiring C.packing G} {w : Solution} {r k : C.Piece} {v : Fin n}
  {P : Fin n → Finset X.Wire} {l : Coupling.Law (List Bool)}
  {a b c : ↥(fiber k)}

open Gap.Ear.Wiring
/-! The only remaining ordinary terminal calls at their assigned ear price
are two-site calls and pivots. Closed and three-site calls use the actual
station, including the case of three mutually dependent exit bits. -/

def PriceGap (X : Wiring C.packing G) (r k : C.Piece) :=
  k ≠ r ∧ C.Ordinary k ∧ (Mandate.TwoSite X k (Mandate.rate X k) ∨
    (Nonempty (X.Pivot k) ∧ base k ≤ Mandate.rate X k ∧
      ∀ L : X.Pivot k, ¬ C.packing.Adj (X.a L.e) (X.a L.d)))

theorem ordinary_price (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (hv : C.owner v = r) (hz : Outer.Bundled (encoding h hw) P l)
    (hi : ∀ y ∈ fiber k, P y = X.requestAt k y)
    (hk : k ≠ r) (ord : C.Ordinary k)
    (hs : Mandate.Terminal X k (Mandate.rate X k) ∨
      Nonempty (X.Pivot k) ∧ base k ≤ Mandate.rate X k)
    (hn : ¬ PriceGap X r k) :
    InnerEarns d X w v l k (Loans.invoice X r k) := by
  have hi' : Loans.invoice X r k = Mandate.rate X k + 2 * C.allowance k := by
    rw [Loans.invoice,Loans.adjustment,ite_eq_left (And.intro hk ord),limit,ite_eq_right hk]
    ring
  rcases hs with (ht|ht|ht)|⟨hp,hb⟩
  · exact (hn ⟨hk,ord,.inl ht⟩).elim
  · rw [hi']
    exact InnerEarns.mono (internal_trio h hw hm hk hz hi ord ht)
      (le_add_of_nonneg_right (by positivity))
  · rw [hi']
    exact InnerEarns.mono (closed_rows h hw (down hm.1 hm.2.1) hz (hm.2.1 k hk) ord ht)
      (le_add_of_nonneg_right (by positivity))
  have h' : ¬ ∀ L : X.Pivot k, ¬ C.packing.Adj (X.a L.e) (X.a L.d) :=
    fun hf => hn ⟨hk,ord,.inr ⟨hp,hb,hf⟩⟩
  push Not at h'
  obtain ⟨L,ha⟩ := h'
  apply InnerEarns.mono (internal_due_rows h hw hm hv hz hi (pivot_adjacent hm hk ord L ha))
  rw [hi',limit,ite_eq_right hk]
  linarith

def PriceFailure (X : Wiring C.packing G) (r k : C.Piece) :=
  (PriceGap X r k ∧ (Mandate.rate X k < base k ∨ ¬ InternalDue X r k)) ∨
    (¬ C.Ordinary k ∧ RingBarrier X r k ∧ ¬ InternalDue X r k)

theorem price_without_gap (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (hv : C.owner v = r) (hz : Outer.Bundled (encoding h hw) P l)
    (hi : ∀ y ∈ fiber k, P y = X.requestAt k y)
    (ha : Mandate.Remaining X r k) (hn : ¬ PriceFailure X r k) :
    InnerEarns d X w v l k (Loans.invoice X r k) := by
  by_cases ho : C.Ordinary k
  · obtain ⟨hk,ht⟩ : k ≠ r ∧ (Mandate.Terminal X k (Mandate.rate X k) ∨
        Nonempty (X.Pivot k) ∧ base k ≤ Mandate.rate X k) := by
      rcases ha with ⟨_,_,hc,_⟩|⟨hk,_,ht⟩|⟨_,hh,_⟩
      · exact (hc.2.1 (Cover.Installed.closed_circle X ho)).elim
      · exact ⟨hk,ht⟩
      exact (hh ho).elim
    by_cases hp : PriceGap X r k
    · have hx : base k ≤ Mandate.rate X k :=
        le_of_not_gt fun he => hn (.inl ⟨hp,.inl he⟩)
      have hi' : InternalDue X r k := by_contra fun he => hn (.inl ⟨hp,.inr he⟩)
      apply InnerEarns.mono (internal_due_rows h hw hm hv hz hi hi')
      rw [Loans.invoice,Loans.adjustment,ite_eq_left (And.intro hk ho)]
      linarith
    exact ordinary_price h hw hm hv hz hi hk ho ht hp
  have hx : InternalDue X r k := by
    rcases ring_branch hm ha ho with he|he
    · exact he.due hm
    exact by_contra fun hi' => hn (.inr ⟨ho,he,hi'⟩)
  rw [Loans.invoice,Loans.adjustment,ite_eq_right (fun hh => ho hh.2),add_zero]
  exact internal_due_rows h hw hm hv hz hi hx

end Poly.Layout.Physical
