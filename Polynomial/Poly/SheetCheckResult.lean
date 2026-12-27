import Poly.SheetCheckLimits
import Poly.SheetCheckMachine
import Poly.QuietCheckResult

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
variable {u : Sheet}

theorem checked_iff (h : Recorded d C) (hw : Written d C X w) :
    checked (job d C r) w (name d C k) D u = true ↔
      ∃ (Z : Finset (Fin n)) (x y : ↥Z) (i j : X.Wire), SheetSpec h hw k Z x y i j u ∧
        ∀ e, X.a e ∈ Z ∨ X.b e ∈ Z → ((encoding h hw).idx e).val ∉ D := by
  let H := graph (graphInput G,d) w.1
  let test := Check.limits H (row (fibers d) (name d C k)) D (innerGates ((graphInput G,d),w)) u
  change (H.verts.any fun x => H.verts.any fun y => test x y && checkedMatrix d u x y) = true ↔ _
  have hv : H.verts = List.range n := (tape h hw).verts
  simp only [hv,List.any_eq_true,List.mem_range,Bool.and_eq_true]
  constructor
  · rintro ⟨a,ha,b,hb,he,hm⟩
    let Z := univ.filter fun v : Fin n => v.val ∈ u.1.1
    have hz (v : Fin n) : v.val ∈ u.1.1 ↔ v ∈ Z := by simp [Z]
    let x := (⟨a,ha⟩ : Fin n)
    let y := (⟨b,hb⟩ : Fin n)
    obtain ⟨hne,hx,hy,hs,hq,i,j,hi,hj,hd,hc,hl,hr,ht⟩ :=
      (Check.limits_iff (k:=k) (D:=D) h hw hz x y).mp he
    obtain ⟨ho,hp,hw',hbound⟩ := (checkedMatrix_iff h hz ⟨x,hx⟩ ⟨y,hy⟩).mp hm
    exact ⟨Z,⟨x,hx⟩,⟨y,hy⟩,i,j,⟨hs,hq,fun h => hne (congrArg Subtype.val h),hd,hc,hl,hr,hz,
      hi,hj,ho,hp,hw',hbound⟩,ht⟩
  rintro ⟨Z,x,y,i,j,hs,ht⟩
  refine ⟨_,x.val.isLt,_,y.val.isLt,?_,(checkedMatrix_iff h hs.verts x y).mpr
    ⟨hs.outside,hs.physical,hs.odd,hs.bound⟩⟩
  exact (Check.limits_iff h hw hs.verts x.val y.val).mpr
    ⟨Subtype.val_injective.ne hs.distinct,x.property,y.property,hs.sub,hs.quiet,i,j,hs.first,
      hs.second,hs.diff,hs.cut,hs.left,hs.right,ht⟩

end Poly.Layout.Physical.Remote
