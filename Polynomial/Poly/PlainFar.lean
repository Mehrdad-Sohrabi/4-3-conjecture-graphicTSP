import Poly.PlainFrame

namespace Poly.Plain
open Poly.Layout Poly.Pathway Poly.Trim GraphicTSP GraphicTSP.Input Gap Gap.Contraction Gap.Ear Finset
open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
    {s t : List ℕ} {o x : C.Piece} {f : Frame} {hint : Layout.Pair}
variable {q : ↥(partSet d C f.2.1)} {a b : Layout.Edges d C f.1 f.2.1} {j : Job}

abbrev innerEnd {V E : Type} [DecidableEq V] {L : Links.Ends V E}
    {K D : Finset V} (q : ↥D) (a : Live L K D) := ∃ v ∈ D, L.joins a.val q.val v

theorem other_end (h : Recorded d C) (hf : Dispatch.Framed hint d C o x s f)
    (ha : Spot q a) :
    2 ≤ Pathway.other (name d C q.val + 2) (Dispatch.edgeCode hint d C f.1 f.2.1 (some a)) ↔
      innerEnd q a := by
  let K := partSet d C f.1
  let D := partSet d C f.2.1
  let L := Ear.core C.exterior K D
  let u := raiseSide C.exterior K D (Dispatch.divide hint d G C f.1)
  let y := far L none u (some q) a
  have hh := (model h hf).opp
    ((at_q (L:=L) (side:=u) (Option.some_ne_none q) a).mpr ha)
  change Pathway.other (name d C q.val + 2)
    (Dispatch.edgeCode hint d C f.1 f.2.1 (some a)) = Layout.point d C f.2.1 y at hh
  rw [hh]
  have hfar : L.joins a (some q) (project none y) := projected (far_end (side:=u) (Option.some_ne_none q) ha)
  have he : 2 ≤ Layout.point d C f.2.1 y ↔ ∃ w : ↥D, project none y = some w := by
    cases y with
    | none => simp [Layout.point,Ear.project]
    | some y =>
      cases y with
      | none => simp [Layout.point,Ear.project]
      | some v => exact iff_of_true (Nat.le_add_left ..) ⟨v,rfl⟩
  rw [he]
  constructor
  · rintro ⟨w,hw⟩
    rw [hw] at hfar
    exact ⟨w.val,w.property,by simpa only [L,Links.Ends.joins,Ear.core,view_some] using hfar⟩
  rintro ⟨v,hv,hv'⟩
  let w : ↥D := ⟨v,hv⟩
  have ht : L.joins a (some q) (some w) := by
    simpa only [L,Links.Ends.joins,Ear.core,view_some] using hv'
  refine ⟨w,?_⟩
  unfold Links.Ends.joins at hfar ht
  grind

theorem twins_iff (h : Recorded d C) (hf : Dispatch.Framed hint d C o x s f)
    (hj : Found hint d C f q a b) :
    keyJob hint d C f q a b ∈ twins (work G d f) ↔ innerEnd q a ∨ innerEnd q b := by
  rw [twins,List.mem_filter,and_iff_right hj.1,Bool.or_eq_true,
    decide_eq_true_eq,decide_eq_true_eq]
  exact or_congr (other_end h hf hj.2.1) (other_end h hf hj.2.2)

end Poly.Plain
