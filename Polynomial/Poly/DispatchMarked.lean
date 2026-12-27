import Poly.DispatchUnmarked
import Poly.MarkCertificate

/-! # Accounting for an extended marked stage on the actual physical edges -/
namespace Poly.Layout.Dispatch
open Trim Gap Gap.Contraction Gap.Links GraphicTSP Finset Gap.Ear Gap.Ear.Wiring
open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
    {o r : C.Piece} {T K U D : Finset C.Piece} {g : C.Piece → C.Piece}
    {B : Finset (Edge C.packing G)} {side : Edge C.packing G → Bool}
    {old : Requests C.Piece (Edge C.packing G)} {v : C.Piece → ℕ}
    {W J : Type} [Fintype W] [Fintype J]
    {P : Layer.Plan C.exterior K D side (rooted C o) (Contraction.prescribed C.packing) r}
    {Y : Layer.Frame P W J}

theorem permit_iff (h : Recorded d C) {e : Edge C.packing G} {i j : C.Piece}
    (hj : C.exterior.joins e i j) :
    Sprout.permit Y (Mark.numbering d C) (canExtend C) i e ↔
      Sprout.permit Y C.mixed (canExtend C) i e := by
  have ht (u : Y.Index) (hu : Y.start u = i) :
      C.owner (C.contact i (Y.edge u)) = i :=
    Mark.incident (j:=Y.stop u) (hu ▸ Y.joins_edge u)
  constructor
  · rintro ⟨u,w,hn,hu,hw,hq,he,hne⟩
    exact ⟨u,w,hn,hu,hw,hq,(Mark.actual h (ht u hu) (ht w hw)).mp he,
      mt (Mark.actual h (ht u hu) (Mark.incident hj)).mpr hne⟩
  rintro ⟨u,w,hn,hu,hw,hq,he,hne⟩
  exact ⟨u,w,hn,hu,hw,hq,(Mark.actual h (ht u hu) (ht w hw)).mpr he,
    mt (Mark.actual h (ht u hu) (Mark.incident hj)).mp hne⟩

theorem marked_step (h : Recorded d C) (hg : TwoConnected G) (hn : 3 ≤ Fintype.card (Fin n))
    (ho : old K = side) (hk : Private (Separation.graph C.exterior) Tᶜ K)
    (hD : Ear.Block C.exterior K D g) (hr : o ∉ T)
    (hp : Prior C.exterior T univ) (ht : Layer.Parents C.exterior (Contraction.prescribed C.packing) T)
    (hroot : SingleRoot (Contraction.prescribed C.packing) K r)
    (hx : Layer.Cross (Contraction.prescribed C.packing) K → SingleRoot (Separation.graph C.exterior) K r)
    (hh : ∀ j, Attached C.exterior j K → Layer.Respects C.mixed K j side)
    (N : Layer.Guarded C.rail (Mark.numbering d C) Y)
    (Z : Sprout.Extra Y (Mark.numbering d C) (canExtend C) U B v)
    (H : Sprout.Closed Y (Mark.numbering d C) (canExtend C) B v) :
    SettledStep C o T K U B old old v := by
  have Zm : Sprout.Extra Y C.mixed (canExtend C) U B v := by
    refine ⟨Z.grows,Z.keeps,Z.sub,Z.within,Z.solid,Z.up,Z.unchanged,?_,Z.unique,Z.remote⟩
    intro i hi e he he' hl
    exact (permit_iff h hl.choose_spec.1).mp (Z.valid i hi e he he' hl)
  have Hm : Sprout.Closed Y C.mixed (canExtend C) B v := by
    intro i hi hw e he ht j hj
    exact H i hi hw e he ((permit_iff h hj).mpr ht) j hj
  have hm : Contraction.prescribed C.packing ≤ Separation.graph C.exterior :=
    fun _ _ he => host_adj (graph_mono C.packing_host he)
  have hA (i) (hi : i ∈ D) (j) (hj : j ∈ D ∨ j ∉ K) (he : (Contraction.prescribed C.packing).Adj i j) :
      rooted C o i := .inr ⟨j,he,Layer.faces_out hk hD hp hr ⟨i,hi⟩ j (hm he) hj⟩
  have hR (x) (hf : x ∈ K) : Adequate (C.mixed x) :=
    C.mixed_adequate hg hn (r:=o) (ne_of_mem_of_not_mem (hk.sub_compl hf) hr)
  refine ⟨⟨Y.progress.mono Z.grows,Z.sub.trans hD.sub,Z.within,Z.solid,
    by rw [ho];exact (Y.route hD.sub).mono Z.keeps,no_updates _ _ _⟩,
    ht.afterTrunk hm hk hD.toCollapse Z.sub
      (fun i hi j hj he => Z.grows (Y.mandatory ⟨i,hi⟩ (hA i hi j hj he))),?_⟩
  intro F _ hprev _ hb _ u hi he
  obtain ⟨Z',H'⟩ := Sprout.transport Zm Hm hk hD.sub hi he
  have hd := Sprout.original Z' hD.sub
  have hpg : Layer.Page Y (Mark.numbering d C) T F :=
    ⟨Z.keeps.trans hb,hk,hD.sub,hprev,⟨o,hr⟩,hroot.1,fun hcross =>
      let ha : Attached C.exterior r K := ⟨⟨_,hD.sub P.below.choose.property⟩,hx hcross⟩
      ⟨hx hcross,Mark.respects h ha (hh r ha)⟩⟩
  rw [ho]
  refine ⟨.tree Y hD hR Z' H',?_,?_⟩
  · intro x hx y hy hxy
    have hy' : y ∈ D ∨ y ∉ K := hy.imp (fun h => Z.sub h) (mt (fun h => hk.sub_compl h))
    exact Mark.receipt h (N.visible hpg hd ⟨x,Z.sub hx⟩ y hy' hxy (hA x (Z.sub hx) y hy' hxy))
  intro i hi
  by_cases h₁ : rooted C o i
  · exact N.audit hpg hd hr hD hm ⟨i,Z.sub hi⟩ h₁
  exact .inr fun j hj hf => (h₁ (.inr ⟨j,hj,hf⟩)).elim

end Poly.Layout.Dispatch
