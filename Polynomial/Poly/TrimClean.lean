import Poly.TrimSelect
import Poly.PruneBridgeHit
import Poly.RemotePrunedReady

namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime Gap.Links Gap.Labelled Gap.Circle.Stem
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r k : C.Piece}
    {v : Fin n} {S : List ℕ} {T : Rows} {P : Fin n → Finset X.Wire}
    {L : ∀ k, Option (X.Pivot k)}

open Poly.Kernel Poly.Outer.Direct Poly.Weave Poly.Repair ArmPay

variable {f : Desk → Station} {g : Job × Solution → Rows} {l : Coupling.Law (List Bool)}
    {Q : Fin n → Finset X.Wire}

variable {h : Recorded d C} {hw : Written d C X w}

theorem drop_inside (h : Recorded d C) (hw : Written d C X w) (r : C.Piece)
    (e : X.Wire) (he : ((encoding h hw).idx e).val ∈ allDrops d C w r) :
    C.owner (X.a e) = C.owner (X.b e) := (prune_drop h hw he).1

theorem chosen_iff (h : Recorded d C) (hw : Written d C X w) :
    Selected d C w r k ↔ HitMember h hw (allDrops d C w r) k := by
  refine ⟨prune_hit h hw,?_⟩
  rintro ⟨e,he,rfl⟩
  exact (prune_drop h hw he).2

theorem not_pivot (h : Recorded d C) (hw : Written d C X w)
    (hm : Normal X r) (hk : Selected d C w r k) :
    name d C k ∉ targets (job d C r) w := by
  intro hh
  exact ((pruneNames_iff h hw).mp hk).2.1
    ((targets_iff h hw (down hm.1 hm.2.1) hm.1).mp hh).2.1

theorem ticket_localize (hp : LocalTicket h hw P r k) (he : ∀ i ∈ fiber k, Q i = P i) :
    LocalTicket h hw Q r k := by
  constructor
  · intro i hi
    rw [he i hi]
    exact hp.1 _ hi
  intro i hi
  unfold Outer.Pruned.restrict
  rw [he i hi]
  exact hp.2 _ hi

theorem clean_at (ho : Downward X)
    (hp : ∀ i, ¬Selected d C w r (C.owner i) → OnlyAt P X.a X.b i)
    (hq : ∀ k, Selected d C w r k → LocalTicket h hw P r k) :
    (∀ v, P v ⊆ Labelled.inc X.a X.b v) ∧
    (∀ v, ∀ e ∈ P v, ((encoding h hw).idx e).val ∉ allDrops d C w r) := by
  have hm (v) : P v ⊆ Labelled.inc X.a X.b v := by
    by_cases hk : Selected d C w r (C.owner v)
    · exact selected_inc ho hk (hq _ hk) (mem_fiber.mpr rfl)
    exact fun e he => (hp v hk ⟨e,he⟩).1 he
  refine ⟨hm,?_⟩
  intro v e he hx
  have hy := drop_inside h hw r _ hx
  have hv : C.owner (X.a e) = C.owner v := by
    rcases (mem_filter.mp (hm v he)).2 with h|h
    · rw [h]
    rw [hy,h]
  have hk := (chosen_iff h hw).mpr (show HitMember h hw (allDrops d C w r) (C.owner v) from ⟨e,hx,hv⟩)
  exact (hq _ hk).1 v (mem_fiber.mpr rfl) e he (from_all h hw hk e (.inl (mem_fiber.mpr hv)) hx)

end Poly.Layout.Physical.Remote
