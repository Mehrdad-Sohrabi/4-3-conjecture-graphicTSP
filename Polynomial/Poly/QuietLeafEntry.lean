import Poly.QuietLeaf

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
    (tk : Patches.Ticket hv.chart (Contraction.inside k) A S x y z.2.1 z.2.2)

include hv tk in
theorem leaf_from_entry (h : Recorded d C) (hw : Written d C X w)
    (hs : Shore.d (Contraction.inside k) S = 2)
    (hne : x ≠ y) {a b : ↥(fiber k)} (ha : a ∉ S) (hb : b ∉ S)
    (hx : (Contraction.inside k).Adj a x.val) (hy : (Contraction.inside k).Adj b y.val)
    (hz : z.1 = ((coords hv.chart a,coords hv.chart b),coords hv.chart x.val,coords hv.chart y.val)) :
    let F := sheet (Physical.graph (graphInput G,d) w.1) V z
    ∃ i j, serial X i = sorted a.val.val x.val.val.val ∧
      serial X j = sorted b.val.val y.val.val.val ∧
      ((∀ v ∈ zone S, v ≠ y.val.val → ¬ X.Active k v) →
        LeafSheetSpec h hw k (zone S) (zoneEquiv S x) (zoneEquiv S y) i j F) ∧
      ((∀ v ∈ zone S, v ≠ x.val.val → ¬ X.Active k v) →
        LeafSheetSpec h hw k (zone S) (zoneEquiv S y) (zoneEquiv S x) j i (swapSheet F)) := by
  intro F
  obtain ⟨i,hi,hl,hu⟩ := in_zone_wire X ha hx
  obtain ⟨j,hj,hr,hv'⟩ := in_zone_wire X hb hy
  have he := (zoneEquiv S).injective.ne hne
  obtain ⟨hd,hc⟩ := zone_cut X hs he hl hu hr hv'
  have hn : (Physical.graph (graphInput G,d) w.1).verts.length = n := by
    simp [Physical.graph,order_eq h]
  have h₁ : F.1.2.1 = ((encoding h hw).idx i).val := by
    change (Physical.graph (graphInput G,d) w.1).edges.idxOf
      (sorted (V.getD z.1.1.1 0) (V.getD z.1.2.1 0)) =
      (Physical.graph (graphInput G,d) w.1).edges.idxOf (serial X i)
    simp only [hz,hi,chart_read hv]
  have h₂ : F.1.2.2 = ((encoding h hw).idx j).val := by
    change (Physical.graph (graphInput G,d) w.1).edges.idxOf
      (sorted (V.getD z.1.1.2 0) (V.getD z.1.2.2 0)) =
      (Physical.graph (graphInput G,d) w.1).edges.idxOf (serial X j)
    simp only [hz,hj,chart_read hv]
  have out (c : Bool) (u v : Fin n) (huv : ¬(u ∈ zone S ∧ v ∈ zone S)) :
      F.mat n c u v = 0 := by
    unfold F
    rw [mat_read hn]
    exact shade_out hv tk.numbering _ _ _ huv
  have phys (c : Bool) : Replacement.Physical (Blocks.part C.packing (zone S))
      (F.state (zone S) c) := by
    unfold F
    rw [state_read (z:=z) hv hn tk]
    exact zone_physical (tk.physical c)
  have odd (c : Bool) (v : ↥(zone S)) :
      Odd (Gap.deg (F.state (zone S) c) v) ↔ c = true ∧ (v = zoneEquiv S x ∨ v = zoneEquiv S y) := by
    unfold F
    rw [state_read (z:=z) hv hn tk,Replacement.transport_deg,tk.odd,
      Equiv.symm_apply_eq,Equiv.symm_apply_eq]
  refine ⟨i,j,hi,hj,fun hq => ⟨zone_sub S,hq,he,hd,hc,hu,hv',zone_read hv tk.numbering,
    h₁,h₂,out,phys,odd,state_bound (z:=z) hv hn tk⟩,
    fun hq => ⟨zone_sub S,hq,he.symm,hd.symm,hc.trans (pair_comm _ _),hv',hu,
      zone_read hv tk.numbering,h₂,h₁,out,phys,?_,state_bound (z:=z) hv hn tk⟩⟩
  exact fun c v => (odd c v).trans (and_congr Iff.rfl or_comm)

end Poly.Layout.Physical.Remote
