import Poly.PruneBridgeOff
import Poly.PruneBridgeOn
import Poly.PruneBridgeConnected

/-! # Combining the old and the replacement requests after simultaneous deletion -/
namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Gap.Labelled Gap.Circle.Stem Poly.Outer.Pruned
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {k : C.Piece}
    {v : Fin n} {P : Fin n → Finset X.Wire}

variable {h : Recorded d C} {hw : Written d C X w} {D : List ℕ}


theorem pruned_bundle (L : ∀ k, Option (X.Pivot k))
    (hd : ∀ e, ((encoding h hw).idx e).val ∈ D → C.owner (X.a e) = C.owner (X.b e))
    (hb : Bypass h hw D)
    (hl : ∀ e, ((encoding h hw).idx e).val ∈ D → L (C.owner (X.a e)) = none)
    (hq : ∀ v, ¬ HitMember h hw D (C.owner v) → OnlyAt P X.a X.b v)
    (hs : ∀ v, HitMember h hw D (C.owner v) →
      OnlyAt (Outer.Pruned.restrict (encoding h hw) D P) (fun e => X.a e.val) (fun e => X.b e.val) v) :
    Bundle (Outer.Pruned.restrict (encoding h hw) D (req L P))
      (fun e => Batch.source L e.val) (fun e => X.b e.val) := by
  intro v
  by_cases hv : HitMember h hw D (C.owner v)
  · obtain ⟨e,he,he'⟩ := hv
    have hn := hl e he
    rw [he'] at hn
    have heq : Outer.Pruned.restrict (encoding h hw) D (req L P) v =
        Outer.Pruned.restrict (encoding h hw) D P v := by
      unfold Outer.Pruned.restrict
      rw [same_req hn (mem_fiber.mpr rfl)]
    rw [heq]
    exact on_preserve L hl hn (hs v ⟨e,he,he'⟩)
  exact off_preserve L hd hb hv (off_legal L (hq v hv))

theorem pruned_active (L : ∀ k, Option (X.Pivot k))
    (hd : ∀ e, ((encoding h hw).idx e).val ∈ D → C.owner (X.a e) = C.owner (X.b e))
    (hl : ∀ e, ((encoding h hw).idx e).val ∈ D → L (C.owner (X.a e)) = none)
    (ha : ∀ v, ∀ e ∈ P v, ((encoding h hw).idx e).val ∉ D) :
    ∀ v, ∀ e ∈ req L P v, ((encoding h hw).idx e).val ∉ D := by
  intro v e he
  have hv : v ∈ fiber (C.owner v) := mem_fiber.mpr rfl
  cases hh : L (C.owner v) with
  | none =>
    rw [same_req hh hv] at he
    exact ha v e he
  | some l =>
    rw [changed_req hh hv] at he
    have hn : ¬ HitMember h hw D (C.owner v) := by
      rintro ⟨i,hi,hi'⟩
      have hh' := hl i hi
      rw [hi',hh] at hh'
      contradiction
    have hq := l.legal (Batch.valid L) C.subcubic (Batch.moved L hh) v ⟨e,he⟩
    exact off_clean L hd hn (mem_filter.mp (hq.1 he)).2

end Poly.Layout.Physical.Remote
