import Poly.PlainCode

namespace Poly.Plain
open Poly.Layout Poly.Trim GraphicTSP GraphicTSP.Input Gap Gap.Contraction Gap.Ear Finset
open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
    {i : C.Piece} {z w : Edge C.packing G}

theorem contact_idx (h : Recorded d C) (hz : hits C.exterior i z) :
    pin d (name d C i + 2) (code z) = (C.contact i z).val ∧ C.owner (C.contact i z) = i := by
  have hc : C.owner z.val.1 ≠ C.owner z.val.2 := z.property.2.1
  change C.owner z.val.1 = i ∨ C.owner z.val.2 = i at hz
  change _ = (if C.owner z.val.1 = i then z.val.1 else z.val.2).val ∧
    C.owner (if C.owner z.val.1 = i then z.val.1 else z.val.2) = i
  unfold pin Layout.code sorted
  split <;> simp only [Nat.add_right_cancel_iff,← name_owner h,(name_inj h).eq_iff] <;>
    split_ifs <;> grind

theorem port_eq (h : Recorded d C) (hz : hits C.exterior i z) (hw : hits C.exterior i w) :
    port d (name d C i + 2) (code z) = port d (name d C i + 2) (code w) ↔
      (C.mixed i).port z = (C.mixed i).port w := by
  obtain ⟨h₁,hz⟩ := contact_idx h hz
  obtain ⟨h₂,hw⟩ := contact_idx h hw
  simp only [port,h₁,h₂,Nat.add_sub_cancel,plain_iff h,Prod.mk.injEq,← Fin.ext_iff]
  split
  · rename_i hi
    rw [C.mixed_plain hi,(free_distinct _ _).eq_iff,code_inj.eq_iff]
    exact and_iff_right_of_imp (fun he => congrArg _ he)
  rename_i hi
  rw [ports_iff hz hw hi]
  exact and_iff_left rfl

theorem on_wheel (ho : C.Ordinary i) (hz : C.owner (C.contact i z) = i) :
    let W := C.ordinary_wheel ho
    W.point (W.port z) = C.contact i z := by
  intro W
  have he : W.port z = W.pos (C.contact i z) := by
    unfold Wheel.port Cover.contact
    split <;> rfl
  rw [he,W.point_pos hz]

theorem quick (h : Recorded d C) (hz : hits C.exterior i z) (hw : hits C.exterior i w)
    (hn : (C.mixed i).port z ≠ (C.mixed i).port w) :
    (!(ordinary d (name d C i)) ||
      !(balanced (hostRows (graphInput G)) (row (fibers d) (name d C i))
      (pin d (name d C i + 2) (code z)) (pin d (name d C i + 2) (code w)))) ↔
      Circle.Close ((C.mixed i).port z) ((C.mixed i).port w) ∨
      (C.mixed i).chord ((C.mixed i).port z) ((C.mixed i).port w) := by
  simp only [Bool.or_eq_true,Bool.not_eq_true',← Bool.not_eq_true,ordinary_iff h]
  by_cases ho : C.Ordinary i
  · obtain ⟨h₁,hz⟩ := contact_idx h hz
    obtain ⟨h₂,hw⟩ := contact_idx h hw
    rw [h₁,h₂,← on_wheel ho hz,← on_wheel ho hw]
    rw [C.mixed_ordinary ho,C.coordinates_ordinary ho] at hn ⊢
    let W := C.ordinary_wheel ho
    obtain ⟨hv,hs⟩ := cell h i
    exact ⟨fun hh => usable W hv hs hn (hh.resolve_left (not_not.mpr ho)),
      fun hh => .inr (hh.elim (close_ok W hv hs hn) (chord_ok W hv hs hn))⟩
  refine iff_of_true (.inl ho) (.inr ?_)
  unfold Cover.mixed
  rw [ite_eq_right ho]
  by_cases hp : Contraction.Plain i
  · rw [ite_eq_left hp]; trivial
  rw [ite_eq_right hp]; trivial

end Poly.Plain
