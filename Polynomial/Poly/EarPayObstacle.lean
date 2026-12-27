import Poly.EarPayBranch
import Poly.CenterRunResult
import Poly.CriticalRunBudget

namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Poly.Repair Dispatch Trim Poly.Weave Poly.Kernel Poly.Weave.Hybrid
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
  {X : Wiring C.packing G} {w : Solution} {r k : C.Piece} {v : Fin n}
  {P : Fin n → Finset X.Wire} {l : Coupling.Law (List Bool)}
  {a b c : ↥(fiber k)}

open Gap.Ear.Wiring
namespace ArmPay

def Branch (X : Wiring C.packing G) (k : C.Piece) :=
  X.Admissible k ∧ Nonempty (X.Pivot k) ∧ ¬ ThreeExitCut X k ∧
    2 ≤ (Entering X k).card ∧ ∀ L : X.Pivot k, ¬ C.packing.Adj (X.a L.e) (X.a L.d)

def Center (X : Wiring C.packing G) (k : C.Piece) :=
  (∃ e f : ↥X.labels, X.outs k = {.inr e,.inr f} ∧ X.PairAt C.coordinates k e f) ∧
    CenterObstacle X k

def Obstacle (X : Wiring C.packing G) (r k : C.Piece) :=
  LimitGap X r k ∧
  ((k ≠ r ∧ C.Ordinary k ∧ EarPay.rate X k = base k ∧ (X.outs k).card = 2 ∧
    (Branch X k ∨ Center X k)) ∨
  (¬ C.Ordinary k ∧ RingBarrier X r k ∧ ¬ RingOffer X r k ∧
    (k = r → (activeVertices X k).card = 2 → ¬ ShortRings C k)))

theorem classified (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (hv : C.owner v = r) (hz : Outer.Bundled (encoding h hw) P l)
    (hi : ∀ y ∈ fiber k, P y = X.requestAt k y)
    (hl : Leaves d C w r k) (ha : Mandate.Remaining X r k)
    (hb : EarPay.Balanced X ({r} : Finset C.Piece)ᶜ)
    (hn : ¬ InnerEarns d X w v l k (invoice X r k)) : Obstacle X r k := by
  have ht : LimitGap X r k := by
    by_contra hs
    apply hn
    have he : limit r k ≤ invoice X r k := by
      by_contra! hh
      obtain ⟨hk,ho,h₁,W,hW⟩ := need_discount hb hh
      exact hn (InnerEarns.mono (odd_income_one h hw hm hk hz hi ho W hW h₁) (invoice_floor hk))
    exact InnerEarns.mono (pay_limit h hw hm hv hz hi ha hs) he
  refine ⟨ht,?_⟩
  rcases ht.2 with ⟨hk,ho,ht',_⟩|⟨ho,hr⟩
  · left
    have he : EarPay.rate X k ≤ invoice X r k := by
      rw [invoice,adjustment,ite_eq_left (And.intro hk ho),limit,ite_eq_right hk]
      linarith [Nat.cast_nonneg (α:=ℝ) (C.allowance k)]
    have ht := hb.2.1 k (mem_filter.mpr ⟨by simp [hk],ho⟩)
    rcases ht with ⟨hr,hs⟩|⟨W,hW,⟨h₁,hr⟩|⟨h₂,hr⟩⟩
    · rw [hr] at he
      refine ⟨hk,ho,hr,?_⟩
      rcases hs with h₁|had|⟨e,f,heq,hp⟩|hh
      · obtain ⟨_,hc⟩ := Mandate.passed_over h hw (down hm.1 hm.2.1) hk hl
        have hh := hc v hv (Cover.Installed.closed_circle X ho)
        have hu : charge X v k ≤ 2 := by unfold charge; split <;> omega
        omega
      · obtain ⟨L⟩ := Mandate.branch_pivot h hw hm hk hl ho had
        have hh : ¬ ThreeExitCut X k := fun hc =>
          hn (InnerEarns.mono (pivot_cut h hw hm hz hi hk ho L hc) he)
        refine ⟨L.size,.inl ⟨had,⟨L⟩,hh,?_,?_⟩⟩
        · exact le_of_not_gt fun ht => hh (cut_of_single L (by omega))
        intro L ha'
        have hd := pivot_adjacent hm hk ho L ha'
        apply hn
        exact InnerEarns.mono (internal_due_rows h hw hm hv hz hi hd)
          (by rw [invoice,adjustment,ite_eq_left (And.intro hk ho),hr]; linarith)
      · obtain ⟨a,b,hp'⟩ := center_pair h hw hm hk hl ho e f heq hp
        refine ⟨hp'.2.1,.inr ⟨⟨e,f,heq,hp⟩,?_⟩⟩
        exact by_contra fun hh => hn (InnerEarns.mono (center_rows h hw hm hk hz hi hl ho e f heq hp hh) he)
      exact (ht' hh).elim
    · rw [hr] at he
      exact (hn (InnerEarns.mono (odd_income_one h hw hm hk hz hi ho W hW h₁) he)).elim
    rw [hr] at he
    exact (hn (InnerEarns.mono (odd_income_two h hw hm hk hz hi ho W hW h₂) he)).elim
  have hno : ¬ RingOffer X r k := fun hh => ht.1 (hh.due hm)
  refine .inr ⟨ho,hr,hno,?_⟩
  rintro rfl hs hc
  exact hno (short_root_offer hm ha hs hc)

end ArmPay

end Poly.Layout.Physical
