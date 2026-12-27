import Poly.QuietSheetBuild
import Poly.QuietSheetSignal

namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical
open Poly.Weave
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r k : C.Piece}
    {v : Fin n} {S : Finset ↥(fiber k)} {T : Rows} {P : Fin n → Finset X.Wire}
    {L : ∀ k, Option (X.Pivot k)}
variable {h : Recorded d C} {hw : Written d C X w} {D : List ℕ}

open Poly.Unlock Poly.Unlock.Seam Poly.Unlock.Register Poly.Block Gap.Slots
variable {p q : ↥(fiber k)}

variable {Z : Finset (Fin n)} {x y : ↥Z} {i j : X.Wire} {s : Sheet}

theorem SheetSpec.signal (hs : SheetSpec h hw k Z x y i j s) (B : X.Wire → Bool)
    (hb : ∀ v, Even ((Labelled.inc X.a X.b v).filter fun e => B e).card) :
    B i = B j ∧ ∀ v, Odd (Accounts.marks X.a X.b Z B v) ↔
      B i = true ∧ (v = x.val ∨ v = y.val) :=
  inner_signal hs.sub hs.cut hs.left hs.right hs.distinct hs.quiet B hb

theorem SheetSpec.parity (hs : SheetSpec h hw k Z x y i j s) (B : X.Wire → Bool)
    (hb : ∀ v, Even ((Labelled.inc X.a X.b v).filter fun e => B e).card) (v : ↥Z) :
    Odd (Gap.deg (s.state Z (B i)) v) ↔ Odd (Accounts.marks X.a X.b Z B v.val) := by
  rw [hs.odd,(hs.signal B hb).2]
  simp only [Subtype.val_inj]

theorem quiet_sheet (h : Recorded d C) (hw : Written d C X w) (hs : RedPatch X k p q S) :
    ∃ (x y : ↥(zone S)) (i j : X.Wire) (s : Sheet),
      s ∈ sheets (graphInput G,d) w (name d C k) ∧ SheetSpec h hw k (zone S) x y i j s := by
  let V := vertices d (name d C k)
  let A := Seam.induced (packing d) V
  have hv : Seam.Located (Equiv.refl (Fin n)) (fiber k) V := locate_station (room_inside h k)
  have hc : Codes A ((Contraction.inside k).comap hv.chart) :=
    hv.codes (show Codes (packing d) (C.packing.comap (Equiv.refl (Fin n))) from packing_codes h)
  obtain ⟨a,b,u,v,hne,hu,hw',ha,hb,z,hz,h₁,t,ht⟩ := hs.2.2.2.2 hv.chart hc
  have tk : Patches.Ticket hv.chart (Contraction.inside k) A S a b z.2.1 z.2.2 :=
    ⟨t,ht,fun c => List.mem_flatMap.mpr
      ⟨z,hz,by cases c <;> simp [Patches.picks,Patches.select]⟩⟩
  obtain ⟨l,m,hm⟩ := sheet_from_entry (z:=z) hv tk h hw hs hne hu hw' ha hb h₁
  exact ⟨_,_,l,m,_,List.mem_map.mpr ⟨z,hz,rfl⟩,hm⟩

end Poly.Layout.Physical.Remote
