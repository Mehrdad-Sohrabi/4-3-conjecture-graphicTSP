import Poly.SheetCheckCut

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

namespace Check
variable {Z : Finset (Fin n)} {u : Sheet}

theorem active (h : Recorded d C) (hw : Written d C X w) (i : Fin n) (hi : i ∈ fiber k) :
    (row (innerGates ((graphInput G,d),w)) i.val).isEmpty = false ↔ X.Active k i := by
  obtain ⟨hp,_⟩ := innerGates_spec h hw
  have ht : (tape h hw).Lists (row (innerGates ((graphInput G,d),w)) i.val)
      (internalsAt X i) := hp.mem i
  have hx : row (innerGates ((graphInput G,d),w)) i.val ≠ [] ↔ (internalsAt X i).Nonempty :=
    (not_congr ((tape h hw).empty_iff ht)).trans ne_empty_iff_nonempty
  rw [List.isEmpty_eq_false_iff,hx,internals_eq X hi,Wiring.requestAt]
  by_cases ha : X.Active k i
  · rw [ite_eq_left ha]
    obtain ⟨e,_,_,_,hh,_⟩ := (show X.Active k i from ha)
    exact iff_of_true ⟨e,of_decide_eq_true hh⟩ ha
  simp [ha]

theorem zone_iff (h : Recorded d C) (hw : Written d C X w)
    (hz : ∀ v : Fin n, v.val ∈ u.1.1 ↔ v ∈ Z) :
    (graph (graphInput G,d) w.1).verts.all (fun i =>
      !(u.1.1.contains i) || ((row (fibers d) (name d C k)).contains i &&
        (row (innerGates ((graphInput G,d),w)) i).isEmpty)) = true ↔
      Z ⊆ fiber k ∧ ∀ v ∈ Z, ¬X.Active k v := by
  rw [(tape h hw).verts]
  simp only [List.all_eq_true,List.mem_range,Bool.or_eq_true,Bool.not_eq_true',←Bool.not_eq_true,
    Bool.and_eq_true,List.contains_iff_mem]
  constructor
  · intro hh
    have both (v : Fin n) (hv : v ∈ Z) :
        v ∈ fiber k ∧ (row (innerGates ((graphInput G,d),w)) v.val).isEmpty = true := by
      rw [← zone_vertex h]
      exact (hh _ v.isLt).resolve_left (not_not.mpr ((hz _).mpr hv))
    exact ⟨fun _ hv => (both _ hv).1,fun v hv ha =>
      (by decide : true ≠ false) ((both _ hv).2.symm.trans ((active h hw v (both _ hv).1).mpr ha))⟩
  rintro ⟨hs,ha⟩ i hi
  let v := (⟨i,hi⟩ : Fin n)
  apply or_iff_not_imp_left.mpr
  intro hx
  have hv := (hz v).mp (not_not.mp hx)
  exact ⟨(zone_vertex h _ _).mpr (hs hv),Bool.eq_true_of_not_eq_false
    (mt (active h hw v (hs hv)).mp (ha v hv))⟩

theorem limits_iff (h : Recorded d C) (hw : Written d C X w)
    (hz : ∀ v : Fin n, v.val ∈ u.1.1 ↔ v ∈ Z) (x y : Fin n) :
    limits (graph (graphInput G,d) w.1) (row (fibers d) (name d C k)) D
      (innerGates ((graphInput G,d),w)) u x.val y.val = true ↔
    x ≠ y ∧ x ∈ Z ∧ y ∈ Z ∧ Z ⊆ fiber k ∧ (∀ v ∈ Z, ¬X.Active k v) ∧
    ∃ i j : X.Wire, u.1.2.1 = ((encoding h hw).idx i).val ∧ u.1.2.2 = ((encoding h hw).idx j).val ∧
      i ≠ j ∧ Accounts.crosses X.a X.b (fiber k) Z = {i,j} ∧
      OuterSite X.a X.b Z i x ∧ OuterSite X.a X.b Z j y ∧
      ∀ e, X.a e ∈ Z ∨ X.b e ∈ Z → ((encoding h hw).idx e).val ∉ D := by
  simp only [limits,sites,Bool.and_eq_true,bne_iff_ne,List.contains_iff_mem,hz,
    edges_iff h hw hz,zone_iff h hw hz,Fin.val_injective.ne_iff]
  constructor
  · rintro ⟨⟨i,j,hi,hj,hn,hc,ht⟩,⟨⟨⟨⟨hxy,hx⟩,hy⟩,ha⟩,hb⟩,hs,hq⟩
    rw [hi,side_iff h hw hz] at ha
    rw [hj,side_iff h hw hz] at hb
    exact ⟨hxy,hx,hy,hs,hq,i,j,hi,hj,hn,hc,ha,hb,ht⟩
  rintro ⟨hxy,hx,hy,hs,hq,i,j,hi,hj,hn,hc,ha,hb,ht⟩
  exact ⟨⟨i,j,hi,hj,hn,hc,ht⟩,⟨⟨⟨⟨hxy,hx⟩,hy⟩,by rw [hi,side_iff h hw hz];exact ha⟩,
    by rw [hj,side_iff h hw hz];exact hb⟩,hs,hq⟩

end Check
end Poly.Layout.Physical.Remote
