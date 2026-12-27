import Poly.SortedResidual

/-! # Structural conditions guaranteeing a successful script -/
namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Gap.Missing Gap.Accounts Poly.Outer.Direct Poly.Layout Poly.Repair Dispatch Trim
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r : C.Piece}
    {k : C.Piece} {P : Fin n → Finset X.Wire}


def Regular (C : Cover G) (r : C.Piece) :=
  ∀ k, ¬ Mandate.Critical C k ∧ (k ≠ r → ¬ C.Ordinary k ∧
    (C.circlePart k → C.allowance k = 0 → 3 ≤ (C.fixedSites k).card))

theorem regular_empty (hg : TwoConnected G) (hm : Normal X r) (h : Recorded d C)
    (hw : Written d C X w) (hs : Regular C r) (k : C.Piece) : ¬Leaves d C w r k := by
  intro ht
  obtain ⟨hne,hh⟩ := (hm.difficult hg h hw ht).resolve_left (hs k).1
  obtain ⟨ho,hc⟩ := (hs k).2 hne
  obtain ⟨hr,hx,_,hy⟩ := hh.resolve_left ho
  have := hc hr hx.1
  omega

theorem total_limit (r : C.Piece) :
    ∑ k, limit r k ≤ 4 * ((n : ℝ) - 1) + 2 * C.defect := by
  exact Block.Pieces.sum_budget r ∅ (by simp) _ (by simp) (fun _ _ => le_rfl)

def rootOf (d : Record) (X : Wiring C.packing G) (w : Solution) (r : C.Piece)
    (v : Fin n) (k : C.Piece) (P : Fin n → Finset X.Wire) : Prop :=
  Leaves d C w r k ∨ ∃ R ⊆ ({v} : Finset (Fin n)),
    Mode d (switches (job d C r) w) X k R (limit r k) P

theorem anchored (hg : TwoConnected G) (hm : Normal X r)
    (h : Recorded d C) (hw : Written d C X w) (hp : LocalPlan h hw r P) :
    ∃ v : Fin n, C.owner v = r ∧ ∀ k, rootOf d X w r v k P := by
  have ho := down hm.1 hm.2.1
  have hstep (k) : ∃ v ∈ fiber k, Leaves d C w r k ∨
      Mode d (switches (job d C r) w) X k (if k = r then {v} else ∅) (limit r k) P := by
    by_cases hk : Leaves d C w r k
    · obtain ⟨v,hv⟩ := Contraction.onto C.packing k
      exact ⟨v,mem_fiber.mpr hv,.inl hk⟩
    obtain ⟨v,hv,hr⟩ := hp.rules ho hm.2.1 (hm.plain_prices hg) hk
    exact ⟨v,hv,.inr hr⟩
  choose v hv hh using hstep
  refine ⟨v r,mem_fiber.mp (hv r),?_⟩
  intro k
  exact (hh k).imp_right fun hm' => ⟨(if k = r then {v k} else ∅),by by_cases he : k = r <;> simp [he],hm'⟩

end Poly.Layout.Physical
