import Poly.RedManyRows
import Poly.RedManyThin

namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Poly.Repair Dispatch Trim Poly.Weave Poly.Kernel Poly.Weave.Hybrid
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
  {X : Wiring C.packing G} {w : Solution} {r k : C.Piece} {v : Fin n}
  {P : Fin n → Finset X.Wire} {l : Coupling.Law (List Bool)}
  {a b c : ↥(fiber k)}

open Gap.Shore Gap.Slots Poly.CycleRun

def ActiveThin (X : Wiring C.packing G) (k : C.Piece) :=
  ∀ y : ↥(fiber k), X.Active k y.val → (neigh (Contraction.inside k) y).card = 2

theorem three_trim_of_thin (h : Recorded d C) (hs : (activeVertices X k).card = 3)
    (hh : ActiveThin X k) : ThreeTrim d X k := by
  let H := CycleRun.cell d C k
  obtain ⟨s,hm,he⟩ := untouched H
  refine ⟨s,hm,?_⟩
  change Cut.Strong (cut3 H s) 2 ∧ (∀ i ∈ (cut3 H s).verts, (cut3 H s).deg i ≤ 3) ∧
    (∀ i ∈ activeVertices X k, (cut3 H s).deg i.val = 2)
  rw [he]
  obtain ⟨x,hx⟩ := card_pos.mp (by rw [hs];decide : 0 < (activeVertices X k).card)
  obtain ⟨hm,hx⟩ := mem_filter.mp hx
  let a : ↥(fiber k) := ⟨x,hm⟩
  have hc := ThinPair.bridgeless (C:=C) (k:=k) (a:=a) (b:=a) (.inl (hh a hx))
  refine ⟨general_strong h hc,?_,?_⟩
  · intro i hi
    rw [general_degree h hc i hi]
    exact (show Subcubic C.packing from C.subcubic).part (fiber k) _
  intro i hi
  obtain ⟨hm,ha⟩ := mem_filter.mp hi
  have hmi : i.val ∈ H.verts := (mem_cell h k _).mpr (mem_fiber.mp hm)
  rw [general_degree h hc i.val hmi]
  exact hh _ ha

theorem red_three_thin_rows (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (hv : C.owner v = r) (hz : Outer.Bundled (encoding h hw) P l)
    (ha : Mandate.Remaining X r k) (ho : ¬ C.circlePart k)
    (hi : ∀ i ∈ fiber k, P i = X.requestAt k i)
    (hs : (activeVertices X k).card = 3) (hh : ActiveThin X k)
    (hf : k = r ∨ (X.outs k).card ≤ C.allowance k + 2) :
    RedEarns3 d X w v l k (limit r k) :=
  red_three_rows h hw hm hv hz ha ho hi hs (three_trim_of_thin h hs hh) hf

end Poly.Layout.Physical
