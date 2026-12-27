import Poly.MarkLeaves
import Poly.MarkBudget
import Poly.SortedPolicy

/-! # Local cases remaining after the ordered and circuit machines -/
namespace Poly.Layout.Mandate
open Trim Gap Gap.Contraction Gap.Links GraphicTSP GraphicTSP.PolyTime Finset
open Gap.Ear Gap.Ear.Wiring Gap.Missing Gap.Labelled Gap.Circle.Stem Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {n : ℕ} {M : SimpleGraph (Fin n)} {C : Cover M}
  {k : C.Piece} {X : Wiring C.packing M} {c : ℝ}
noncomputable section

open Poly.Layout.Physical Poly.Layout.Dispatch Gap.Cover
variable {d : Record} {w : Solution} {r : C.Piece}

def HardCircle (X : Wiring C.packing M) (k : C.Piece) :=
  C.circlePart k ∧ C.RingMember k ∧ ShortCircuit X k ∧
    C.fixedSites k = (X.outs k).image X.a ∧ (C.fixedSites k).card = 2

def Remaining (X : Wiring C.packing M) (r k : C.Piece) :=
  (k = r ∧ ShortSource X k ∧ Critical C k ∧ C.fixedSites k = ∅) ∨
  (k ≠ r ∧ C.Ordinary k ∧
    (Terminal X k (rate X k) ∨ Nonempty (X.Pivot k) ∧ base k ≤ rate X k)) ∨
  (k ≠ r ∧ ¬C.Ordinary k ∧ X.Admissible k ∧ ((Short X k ∧ Critical C k) ∨ HardCircle X k))

theorem plain_prices (hg : TwoConnected M) (hr : X.outs r = ∅)
    (ha : X.OrdinaryGroup ({r} : Finset C.Piece)ᶜ) : PlainPrices X r := by
  intro k hk
  by_cases he : k = r
  · subst k
    simpa [limit,add_sub_right_comm] using root_price hr (.inl hk)
  have hh := ha k (by simp [he]) fun ho => not_plain ho hk
  have hg' : X.GoodAt k := by
    rcases hh with ⟨h,_⟩|h
    · exact h
    exact (nonplain_ring _ h.2.1 hk).elim
  simpa [limit,he] using good_price hg hg' (.inl hk)

theorem remaining (h : Recorded d C) (hw : Written d C X w) (ho : Downward X)
    (ha : X.ForestActive) (hl : ∀ k, X.LinkedExits k) (hg : TwoConnected M)
    (hr : X.outs r = ∅) (hb : Balanced X ({r} : Finset C.Piece)ᶜ)
    (ht : Leaves d C w r k) : Remaining X r k := by
  by_cases he : k = r
  · subst k
    exact .inl ⟨rfl,root_terminal h hw ho ha hr ht⟩
  have hm : k ∈ ({r} : Finset C.Piece)ᶜ := by simp [he]
  by_cases hk : C.Ordinary k
  · have hm' := hb.2.1 k (mem_filter.mpr ⟨hm,hk⟩)
    exact .inr (.inl ⟨he,hk,ordinary_terminal h hw ho he ht hk hm'⟩)
  have hh := hb.1 _ hm hk
  exact .inr (.inr ⟨he,hk,hh,nonordinary_terminal h hw ho ha (hl k) hg he ht hk hh⟩)

theorem outcome (h : Recorded d C) (hg : TwoConnected M) (hn : 3 ≤ Fintype.card (Fin n)) (r : C.Piece) :
    ∃ X : Wiring C.packing M, Written d C X (layout (job d C r)) ∧ X.outs r = ∅ ∧
      (∀ i, i ≠ r → X.Outlet i) ∧ X.ForestActive ∧ (∀ k, X.LinkedExits k) ∧
      Balanced X ({r} : Finset C.Piece)ᶜ ∧ PlainPrices X r ∧
      ∀ k, Leaves d C (layout (job d C r)) r k → Remaining X r k := by
  obtain ⟨X,hw,hr,he,ha,hl,hb⟩ := layout_allocated h hg hn r
  exact ⟨X,hw,hr,he,ha,hl,hb,plain_prices hg hr hb.1,
    fun k ht => remaining h hw (down hr he) ha hl hg hr hb ht⟩

end
end Poly.Layout.Mandate
