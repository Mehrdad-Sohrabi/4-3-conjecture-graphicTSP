import Poly.CycleRunCore
import Poly.CycleRunRoom

/-! # Discharging connectivity and cubic kernel hypotheses at the station -/
namespace Poly.CycleRun
open GraphicTSP Poly.Weave Poly.Trim Poly.Layout Poly.Cut Finset
open Gap Gap.Contraction Gap.Slots Gap.Shore Poly.Unlock.Register
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record} {k : C.Piece}

theorem cell_size (h : Recorded d C) (k : C.Piece) :
    (cell d C k).card = (fiber k).card := by
  have he := Fintype.card_congr (numbering (room_inside h k))
  rw [Fintype.card_fin,Fintype.card_coe] at he
  exact he

theorem cell_strong (h : Recorded d C) (ho : C.Ordinary k) :
    Strong (cell d C k) 2 := by
  rintro S ⟨hs,⟨i,hi⟩,j,hj,hj'⟩
  let a := node (k:=k) h (List.mem_toFinset.mp (hs hi))
  let b := node (k:=k) h hj
  have hc := Physical.ThinPair.bridgeless (C:=C) (k:=k) (a:=a) (b:=b) (.inl (Mandate.ordinary_degree ho _))
  rw [width h ho]
  exact hc _ a (mem_univ _) (mem_filter.mpr ⟨mem_univ _,hi⟩) b (mem_univ _)
    (fun h => hj' (mem_filter.mp h).2)

theorem cell_degree (h : Recorded d C) (ho : C.Ordinary k) :
    ∀ x ∈ (cell d C k).verts, (cell d C k).deg x = 2 := by
  intro x hx
  let a := node (k:=k) h hx
  have he : scope (C:=C) k {x} = {a} := by
    ext i
    simp only [scope,mem_filter,mem_singleton,mem_univ,true_and]
    exact ⟨fun hh => Subtype.ext (Fin.ext hh),fun hh => hh ▸ rfl⟩
  rw [← delta_singleton (room_inside h k).wf,width h ho,he,Shore.singleton,Mandate.ordinary_degree ho]

variable {a b c : ↥(fiber k)} {w : Dispatch.Solution}
theorem three_kernel (h : Recorded d C) (ho : C.Ordinary k)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    let J := trioKernel (prep (graphInput G,d) w (name d C k) (a.val.val,b.val.val,c.val.val))
    Cut.Kernel J ∧ Cut.Block J {a.val.val,b.val.val,c.val.val} := by
  exact three_hub (H:=cell d C k) (room_inside h k).wf (cell_strong h ho) (cell_degree h ho)
    ((mem_cell h k _).mpr (mem_fiber.mp a.property))
    ((mem_cell h k _).mpr (mem_fiber.mp b.property))
    ((mem_cell h k _).mpr (mem_fiber.mp c.property))
    (fun e => ab (Subtype.ext (Fin.ext e))) (fun e => ac (Subtype.ext (Fin.ext e)))
    (fun e => bc (Subtype.ext (Fin.ext e)))

end Poly.CycleRun
