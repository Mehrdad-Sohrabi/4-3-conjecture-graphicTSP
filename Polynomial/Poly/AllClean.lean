import Poly.AllSelectCore
import Poly.RemotePrunedReady

namespace Poly.Layout.Physical.Remote.All
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime Gap.Links Gap.Labelled Gap.Circle.Stem
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r k : C.Piece}
    {v : Fin n} {S : List ℕ} {T : Rows} {P Q : Fin n → Finset X.Wire}
    {L : ∀ k, Option (X.Pivot k)} {h : Recorded d C} {hw : Written d C X w}
    {l : Coupling.Law (List Bool)}
open Poly.Kernel Poly.Outer.Direct Poly.Weave Poly.Repair ArmPay

theorem selected_inc (ht : Clean h hw P r k) (hi : v ∈ fiber k) :
    P v ⊆ Labelled.inc X.a X.b v := by
  intro e he
  let D := pickList d C w r k
  let y : Kept h hw D := ⟨e,ht.1 v hi e he⟩
  have hy : y ∈ Outer.Pruned.restrict (encoding h hw) D P v :=
    mem_filter.mpr ⟨mem_univ _,he⟩
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ((ht.2 v hi ⟨y,hy⟩).2.1 hy)).2⟩

theorem selected_only (hb : Detour h hw (allDrops d C w r)) (hk : Selected d C w r k)
    (ht : Clean h hw P r k) (hi : v ∈ fiber k) :
    OnlyAt (Outer.Pruned.restrict (encoding h hw) (allDrops d C w r) P)
      (fun e => X.a e.val) (fun e => X.b e.val) v := by
  apply patch_detour (All.drop_inside h hw r) hb hi
    (All.from_list h hw hk) (fun e he => All.from_all h hw hk e (.inl (mem_fiber.mpr he)))
  exact fun he => (ht.2 v hi he).2

theorem clean_at
    (hp : ∀ i, ¬Selected d C w r (C.owner i) → OnlyAt P X.a X.b i)
    (hq : ∀ k, Selected d C w r k → Clean h hw P r k) :
    (∀ v, P v ⊆ Labelled.inc X.a X.b v) ∧
    (∀ v, ∀ e ∈ P v, ((encoding h hw).idx e).val ∉ allDrops d C w r) := by
  have hm (v) : P v ⊆ Labelled.inc X.a X.b v := by
    by_cases hk : Selected d C w r (C.owner v)
    · exact selected_inc (hq _ hk) (mem_fiber.mpr rfl)
    exact fun e he => (hp v hk ⟨e,he⟩).1 he
  refine ⟨hm,?_⟩
  intro v e he hx
  have hy := All.drop_inside h hw r _ hx
  have hv : C.owner (X.a e) = C.owner v := by
    rcases (mem_filter.mp (hm v he)).2 with h|h
    · rw [h]
    rw [hy,h]
  have hk := hit_selected h hw (show HitMember h hw (allDrops d C w r) (C.owner v) from ⟨e,hx,hv⟩)
  exact (hq _ hk).1 v (mem_fiber.mpr rfl) e he (All.from_all h hw hk e (.inl (mem_fiber.mpr hv)) hx)

theorem clean_bundle (L : ∀ k, Option (X.Pivot k))
    (hb : Detour h hw (allDrops d C w r))
    (hl : ∀ k, Selected d C w r k → L k = none)
    (hq : ∀ v, ¬ Selected d C w r (C.owner v) → OnlyAt P X.a X.b v)
    (hs : ∀ k, Selected d C w r k → Clean h hw P r k) :
    Bundle (Outer.Pruned.restrict (encoding h hw) (allDrops d C w r) (req L P))
      (fun e => Batch.source L e.val) (fun e => X.b e.val) := by
  let D := allDrops d C w r
  have hd (e) (he : ((encoding h hw).idx e).val ∈ D) :
      L (C.owner (X.a e)) = none := hl _ (All.prune_drop h hw he).2
  intro v
  by_cases hv : Selected d C w r (C.owner v)
  · have hn := hl _ hv
    have heq : Outer.Pruned.restrict (encoding h hw) D (req L P) v =
        Outer.Pruned.restrict (encoding h hw) D P v := by
      unfold Outer.Pruned.restrict
      rw [same_req hn (mem_fiber.mpr rfl)]
    rw [heq]
    exact on_preserve L hd hn (selected_only hb hv (hs _ hv) (mem_fiber.mpr rfl))
  exact other_detour L (All.drop_inside h hw r) hb (mt (hit_selected h hw) hv) (off_legal L (hq v hv))

end Poly.Layout.Physical.Remote.All
