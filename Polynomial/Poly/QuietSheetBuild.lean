import Poly.QuietSheetRead
import Poly.QuietSheetSpec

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

variable {V : List ℕ} {H : MGraph} {z : Detached.Entry} {x y : ↥S} {A : Rows}
    (hv : Seam.Located (Equiv.refl (Fin n)) (fiber k) V)
    (hn : H.verts.length = n)
    (tk : Patches.Ticket hv.chart (Contraction.inside k) A S x y z.2.1 z.2.2)

include hn in
theorem mat_read (V : List ℕ) (z : Detached.Entry) (b : Bool) :
    (sheet H V z).mat n b = tourMatrix n (shade n V z.2.1 (Patches.select z.2.2 b)) := by
  cases b <;> simp [Sheet.mat,sheet,Patches.select,hn]

include hv hn tk in
theorem state_read (b : Bool) :
    (sheet H V z).state (zone S) b =
      Replacement.transport (zoneEquiv S) (tk.state b) := by
  funext u v
  obtain ⟨a,rfl⟩ := (zoneEquiv S).surjective u
  obtain ⟨c,rfl⟩ := (zoneEquiv S).surjective v
  rw [Sheet.state,mat_read hn,Replacement.transport,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  exact shade_read hv tk.numbering (Patches.select z.2.2 b) a c

include hv hn tk in
theorem state_bound :
    Gap.length ((sheet H V z).state (zone S) false) +
      2 * Gap.length ((sheet H V z).state (zone S) true) ≤ 4 * ((zone S).card:ℝ) - 6 := by
  rw [state_read hv hn tk,state_read hv hn tk,Replacement.transport_length,
    Replacement.transport_length]
  have hs := tk.valid.2.2
  rw [Fintype.card_congr (zoneEquiv S),Fintype.card_coe] at hs
  exact le_sub_iff_add_le.mpr hs

include hv tk in
theorem sheet_from_entry (h : Recorded d C) (hw : Written d C X w) (hs : RedPatch X k p q S)
    (hne : x ≠ y) {a b : ↥(fiber k)} (ha : a ∉ S) (hb : b ∉ S)
    (hx : (Contraction.inside k).Adj a x.val) (hy : (Contraction.inside k).Adj b y.val)
    (hz : z.1 = ((coords hv.chart a,coords hv.chart b),coords hv.chart x.val,coords hv.chart y.val)) :
    ∃ i j, SheetSpec h hw k (zone S) (zoneEquiv S x) (zoneEquiv S y) i j
      (sheet (Physical.graph (graphInput G,d) w.1) V z) := by
  obtain ⟨i,hi,hl,hu⟩ := in_zone_wire X ha hx
  obtain ⟨j,hj,hr,hv'⟩ := in_zone_wire X hb hy
  have he := (zoneEquiv S).injective.ne hne
  obtain ⟨hd,hc⟩ := zone_cut X hs.2.2.2.1 he hl hu hr hv'
  have hn : (Physical.graph (graphInput G,d) w.1).verts.length = n := by
    simp [Physical.graph,order_eq h]
  refine ⟨i,j,zone_sub S,?_,he,hd,hc,hu,hv',zone_read hv tk.numbering,?_,?_,?_,?_,?_,
    state_bound (z:=z) hv hn tk⟩
  · intro v hv''
    obtain ⟨l,hl',rfl⟩ := mem_image.mp hv''
    exact hs.2.2.1 _ hl'
  · change (Physical.graph (graphInput G,d) w.1).edges.idxOf
      (sorted (V.getD z.1.1.1 0) (V.getD z.1.2.1 0)) =
      (Physical.graph (graphInput G,d) w.1).edges.idxOf (serial X i)
    simp only [hz,hi,chart_read hv]
  · change (Physical.graph (graphInput G,d) w.1).edges.idxOf
      (sorted (V.getD z.1.1.2 0) (V.getD z.1.2.2 0)) =
      (Physical.graph (graphInput G,d) w.1).edges.idxOf (serial X j)
    simp only [hz,hj,chart_read hv]
  · intro c u v huv
    rw [mat_read hn]
    exact shade_out hv tk.numbering _ _ _ huv
  · intro c
    rw [state_read (z:=z) hv hn tk]
    exact zone_physical (tk.physical c)
  intro c v
  rw [state_read (z:=z) hv hn tk,Replacement.transport_deg,tk.odd,
    Equiv.symm_apply_eq,Equiv.symm_apply_eq]

end Poly.Layout.Physical.Remote
