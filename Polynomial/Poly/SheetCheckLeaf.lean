import Poly.SheetCheckLeafMachine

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

namespace Check.Leaf
variable {Z : Finset (Fin n)} {u : Sheet}

theorem zone_iff (y : Fin n) (h : Recorded d C) (hw : Written d C X w)
    (hz : ∀ v : Fin n, v.val ∈ u.1.1 ↔ v ∈ Z) :
    (graph (graphInput G,d) w.1).verts.all (fun i =>
      !(u.1.1.contains i) || ((row (fibers d) (name d C k)).contains i &&
        (i == y.val || (row (innerGates ((graphInput G,d),w)) i).isEmpty))) = true ↔
      Z ⊆ fiber k ∧ ∀ v ∈ Z, v ≠ y → ¬X.Active k v := by
  rw [(tape h hw).verts]
  simp only [List.all_eq_true,List.mem_range,Bool.or_eq_true,Bool.not_eq_true',←Bool.not_eq_true,
    Bool.and_eq_true,List.contains_iff_mem]
  constructor
  · intro hh
    have both (v : Fin n) (hv : v ∈ Z) :
        v ∈ fiber k ∧ ((v.val == y.val) = true ∨ (row (innerGates ((graphInput G,d),w)) v.val).isEmpty = true) := by
      rw [← zone_vertex h]
      exact (hh _ v.isLt).resolve_left (not_not.mpr ((hz _).mpr hv))
    exact ⟨fun _ hv => (both _ hv).1,fun v hv hn ha =>
      (by decide : true ≠ false) (((both _ hv).2.resolve_left (mt beq_iff_eq.mp (Fin.val_injective.ne hn))).symm.trans ((active h hw v (both _ hv).1).mpr ha))⟩
  rintro ⟨hs,ha⟩ i hi
  let v := (⟨i,hi⟩ : Fin n)
  apply or_iff_not_imp_left.mpr
  intro hx
  have hv := (hz v).mp (not_not.mp hx)
  refine ⟨(zone_vertex h _ _).mpr (hs hv),?_⟩
  by_cases he : v = y
  · exact .inl (beq_iff_eq.mpr (congrArg Fin.val he))
  exact .inr (Bool.eq_true_of_not_eq_false (mt (active h hw v (hs hv)).mp (ha v hv he)))

theorem limits_iff (h : Recorded d C) (hw : Written d C X w)
    (hz : ∀ v : Fin n, v.val ∈ u.1.1 ↔ v ∈ Z) (x y : Fin n) :
    limits (graph (graphInput G,d) w.1) (row (fibers d) (name d C k)) D
      (innerGates ((graphInput G,d),w)) u x.val y.val = true ↔
    x ≠ y ∧ x ∈ Z ∧ y ∈ Z ∧ Z ⊆ fiber k ∧ (∀ v ∈ Z, v ≠ y → ¬X.Active k v) ∧
    ∃ i j : X.Wire, u.1.2.1 = ((encoding h hw).idx i).val ∧ u.1.2.2 = ((encoding h hw).idx j).val ∧
      i ≠ j ∧ Accounts.crosses X.a X.b (fiber k) Z = {i,j} ∧
      OuterSite X.a X.b Z i x ∧ OuterSite X.a X.b Z j y ∧
      ∀ e, X.a e ∈ Z ∨ X.b e ∈ Z → ((encoding h hw).idx e).val ∉ D := by
  simp only [limits,sites,Bool.and_eq_true,bne_iff_ne,List.contains_iff_mem,hz,
    edges_iff h hw hz,zone_iff y h hw hz,Fin.val_injective.ne_iff]
  constructor
  · rintro ⟨⟨i,j,hi,hj,hn,hc,ht⟩,⟨⟨⟨⟨hxy,hx⟩,hy⟩,ha⟩,hb⟩,hs,hq⟩
    rw [hi,side_iff h hw hz] at ha
    rw [hj,side_iff h hw hz] at hb
    exact ⟨hxy,hx,hy,hs,hq,i,j,hi,hj,hn,hc,ha,hb,ht⟩
  rintro ⟨hxy,hx,hy,hs,hq,i,j,hi,hj,hn,hc,ha,hb,ht⟩
  exact ⟨⟨i,j,hi,hj,hn,hc,ht⟩,⟨⟨⟨⟨hxy,hx⟩,hy⟩,by rw [hi,side_iff h hw hz];exact ha⟩,
    by rw [hj,side_iff h hw hz];exact hb⟩,hs,hq⟩

end Check.Leaf

theorem checkedLeaf_iff (h : Recorded d C) (hw : Written d C X w) :
    checkedLeaf (job d C r) w (name d C k) D u = true ↔
      ∃ (Z : Finset (Fin n)) (x y : ↥Z) (i j : X.Wire), LeafSheetSpec h hw k Z x y i j u ∧
        ∀ e, X.a e ∈ Z ∨ X.b e ∈ Z → ((encoding h hw).idx e).val ∉ D := by
  let H := graph (graphInput G,d) w.1
  let test := Check.Leaf.limits H (row (fibers d) (name d C k)) D (innerGates ((graphInput G,d),w)) u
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
      (Check.Leaf.limits_iff (k:=k) (D:=D) h hw hz x y).mp he
    obtain ⟨ho,hp,hw',hbound⟩ := (checkedMatrix_iff h hz ⟨x,hx⟩ ⟨y,hy⟩).mp hm
    exact ⟨Z,⟨x,hx⟩,⟨y,hy⟩,i,j,⟨hs,hq,fun h => hne (congrArg Subtype.val h),hd,hc,hl,hr,hz,
      hi,hj,ho,hp,hw',hbound⟩,ht⟩
  rintro ⟨Z,x,y,i,j,hs,ht⟩
  refine ⟨_,x.val.isLt,_,y.val.isLt,?_,(checkedMatrix_iff h hs.verts x y).mpr
    ⟨hs.outside,hs.physical,hs.odd,hs.bound⟩⟩
  exact (Check.Leaf.limits_iff h hw hs.verts x.val y.val).mpr
    ⟨Subtype.val_injective.ne hs.distinct,x.property,y.property,hs.sub,hs.quiet,i,j,hs.first,
      hs.second,hs.diff,hs.cut,hs.left,hs.right,ht⟩

end Poly.Layout.Physical.Remote
