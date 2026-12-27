import Poly.PlainFrame

namespace Poly.Plain
open Poly.Layout Poly.Pathway Poly.Trim GraphicTSP GraphicTSP.Input Gap Gap.Contraction Gap.Ear Finset
open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
    {s t : List ℕ} {o x : C.Piece} {f : Frame} {hint : Layout.Pair}
variable {q : ↥(partSet d C f.2.1)} {a b : Layout.Edges d C f.1 f.2.1} {j : Job}

theorem tap (h : Recorded d C) (i : C.Piece) (w : Edge C.packing G) :
    (leader d (code w).1 + 2 == name d C i + 2 || leader d (code w).2 + 2 == name d C i + 2)
    ↔ hits C.exterior i w := by
  change _ ↔ C.owner w.val.1 = i ∨ C.owner w.val.2 = i
  unfold Layout.code sorted
  split <;> simp only [Bool.or_eq_true,beq_iff_eq,Nat.add_right_cancel_iff,← name_owner h,
    (name_inj h).eq_iff] <;> tauto

theorem separate_iff (h : Recorded d C) (hj : Found hint d C f q a b) :
    separate d (keyJob hint d C f q a b) ↔
      (C.mixed q.val).port a.val ≠ (C.mixed q.val).port b.val := by
  rw [separate,bne_iff_ne]
  exact not_congr (port_eq h ((spot_iff _).mp hj.2.1) ((spot_iff _).mp hj.2.2))

theorem instant_iff (h : Recorded d C) (hj : Found hint d C f q a b)
    (hn : (C.mixed q.val).port a.val ≠ (C.mixed q.val).port b.val) :
    instant (work G d f) (keyJob hint d C f q a b) ↔
      Circle.Close ((C.mixed q.val).port a.val) ((C.mixed q.val).port b.val) ∨
      (C.mixed q.val).chord ((C.mixed q.val).port a.val) ((C.mixed q.val).port b.val) := by
  have he : (keyJob hint d C f q a b).1 - 2 = name d C q.val := Nat.add_sub_cancel _ 2
  simp only [instant,he]
  exact quick h ((spot_iff _).mp hj.2.1) ((spot_iff _).mp hj.2.2) hn

theorem apart_iff (h : Recorded d C) (hj : Found hint d C f q a b)
    {w : Edge C.packing G} (hw : hits C.exterior q.val w) :
    apartPt d (keyJob hint d C f q a b) (code w) ↔
      (C.mixed q.val).port w ≠ (C.mixed q.val).port a.val ∧
      (C.mixed q.val).port w ≠ (C.mixed q.val).port b.val := by
  simp only [apartPt,Bool.and_eq_true,bne_iff_ne]
  exact and_congr (not_congr (port_eq h hw ((spot_iff _).mp hj.2.1)))
    (not_congr (port_eq h hw ((spot_iff _).mp hj.2.2)))

theorem spares_iff (h : Recorded d C) (hj : Found hint d C f q a b) (w : Edge C.packing G) :
    code w ∈ spares (work G d f) (keyJob hint d C f q a b) ↔
      Spare (partSet d C f.1) (partSet d C f.2.1) q (C.mixed q.val) a.val b.val w := by
  unfold spares
  simp only [List.mem_filter,code_mem h,true_and,Bool.and_eq_true,Layout.point,tap h,
    Bool.not_eq_true',← Bool.not_eq_true,active_iff h,Spare,and_assoc]
  exact and_congr_right fun hw => and_congr_right fun _ => apart_iff h hj hw

end Poly.Plain
