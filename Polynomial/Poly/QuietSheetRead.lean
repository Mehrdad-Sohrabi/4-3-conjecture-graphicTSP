import Poly.QuietSheet
import Poly.QuietSheetZone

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

variable {V L : List ℕ} (hv : Seam.Located (Equiv.refl (Fin n)) (fiber k) V)
    (hl : Seam.Located hv.chart S L)

include hv in
theorem chart_read (x : ↥(fiber k)) : V.getD (coords hv.chart x) 0 = x.val.val := by
  have he := hv.get (hv.chart.symm x)
  rw [Equiv.apply_symm_apply] at he
  exact he

include hv hl in
theorem zone_read (x : Fin n) :
    x.val ∈ (L.map fun i => V.getD i 0) ↔ x ∈ zone S := by
  constructor
  · intro hx
    obtain ⟨i,hi,he⟩ := List.mem_map.mp hx
    let j := (⟨i,hl.bounded _ hi⟩ : Fin V.length)
    have h : hv.chart j ∈ S := (hl.match' _).mp (by simp [coords,j,hi])
    have hm := (in_zone _).mpr h
    have ht : (hv.chart j).val = x := Fin.ext
      ((show V.getD i 0 = (hv.chart j).val.val from hv.get j).symm.trans he)
    rwa [ht] at hm
  intro hx
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  exact List.mem_map.mpr ⟨_,(hl.match' a).mpr ha,chart_read hv a⟩

include hv hl in
theorem shade_out (B : Rows) (x y : Fin n) (hn : ¬ (x ∈ zone S ∧ y ∈ zone S)) :
    tourMatrix n (shade n V L B) x y = 0 := by
  rw [shade,read_fill]
  simp only [Bud.slip,Bool.and_eq_true,List.contains_iff_mem]
  split
  · rename_i h
    have h₁ : x ∈ fiber k := (hv.match' _).mp h.1
    have h₂ : y ∈ fiber k := (hv.match' _).mp h.2
    let a : ↥(fiber k) := ⟨x,h₁⟩
    let b : ↥(fiber k) := ⟨y,h₂⟩
    have ha : V.idxOf x.val = coords hv.chart a := hv.index a
    have hb : V.idxOf y.val = coords hv.chart b := hv.index b
    simp only [ha,hb,hl.match']
    exact ite_eq_right (fun h => hn ⟨(in_zone a).mpr h.1,(in_zone b).mpr h.2⟩)
  rfl

include hv hl in
theorem shade_read (B : Rows) (x y : ↥S) :
    tourMatrix n (shade n V L B) x.val.val y.val.val = Unlock.back hl.chart B x y := by
  have ha : V.idxOf x.val.val.val = coords hv.chart x.val := hv.index x.val
  have hb : V.idxOf y.val.val.val = coords hv.chart y.val := hv.index y.val
  have hx : x.val.val.val ∈ V := (hv.match' _).mpr x.val.property
  have hy : y.val.val.val ∈ V := (hv.match' _).mpr y.val.property
  rw [shade,read_fill]
  simp only [Bud.slip,Bool.and_eq_true,List.contains_iff_mem,hx,hy,ha,hb,
    hl.match',x.property,y.property,and_self,ite_true,hl.index]
  rfl

end Poly.Layout.Physical.Remote
