import Poly.MarkScheme

/-! # End-to-end witness for the expanded frame, including every prescribed edge. -/
namespace Poly.Layout.Mark
open Trim Gap Gap.Contraction Gap.Links GraphicTSP GraphicTSP.PolyTime
open Turing.MultiTapeTM ComputableInPolyTime Finset
open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {hint : Pair} {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
  {o r i j x : C.Piece} {s t : List ℕ} {f : Frame} {q : Result}

noncomputable section

def Encodes (d : Record) (q : Result) {U J : Type} [Fintype U] [Fintype J]
    {P : Dispatch.PlanFor hint d C o r q.1} (Y : Ear.Layer.Frame P U J) : Prop :=
  (∀ i : J, prefer d q.1.2.2.2.2.1 q.2.1 (point d C q.1.2.1 (Y.tail i)) (point d C q.1.2.1 (Y.head i)) =
      (Dispatch.edgeCode hint d C q.1.1 q.1.2.1 (Y.label i)).1) ∧
  ∀ z, z ∈ augment (d,q) ↔ ∃ i : J,
    (point d C q.1.2.1 (Y.tail i),point d C q.1.2.1 (Y.head i)) = z

set_option maxHeartbeats 1600000 in
theorem protect (h : Recorded d C) (hf : Dispatch.Framed hint d C o x s q.1)
    (he : q.2.1 = name d C r)
    (P : Dispatch.PlanFor hint d C o r q.1) (hp : Ear.Layer.Loaded C.rail P)
    (ht : TreeRead (fun i => point d C q.1.2.1 i.val) q.2.2.2 P.T) :
    ∃ (U J : Type) (_ : Fintype U) (_ : Fintype J) (Y : Ear.Layer.Frame P U J),
      Nonempty (Ear.Layer.Guarded C.rail (numbering d C) Y) ∧ Encodes d q Y := by
  obtain ⟨U,J,instU,instJ,M,hb,hg,hz,hpairs⟩ := scheme hf P ht
  choose label hj hs using Dispatch.prefer_spec (hint:=hint) (t:=q.1.2.1) h q.1.1 r
  let Y : Ear.Layer.Frame P U J :=
    ⟨Contraction.loopless,M,hb,hz,fun i => label (M.p (M.a i)) (M.p (M.b i)),
      fun i => (hj _ _ (M.physical i)).1⟩
  have read (i : J) :
      prefer d q.1.2.2.2.2.1 q.2.1 (point d C q.1.2.1 (Y.tail i))
        (point d C q.1.2.1 (Y.head i)) =
      (Dispatch.edgeCode hint d C q.1.1 q.1.2.1 (Y.label i)).1 := by
    rw [hf.active,he]
    exact (hj _ _ (M.physical i)).2
  let t (v : Ear.Layer.Twig P) := shade d q C (P.B.parent v.val) v.val
  refine ⟨U,J,instU,instJ,Y,⟨⟨hp,t,?_,fun i => hs _ _,?_,hg⟩⟩,read,hpairs⟩
  · obtain ⟨i,ha,hb'⟩ := M.tree _ P.kept_copy P.apart
    have ha' : Y.tail i = P.u := ha
    have hb'' : Y.head i = P.B.parent P.u := hb'
    have hnone := (Y.dummy i).mpr ha'
    change shade d q C (P.B.parent P.u) P.u = none
    rw [←hb'',←ha',shade,tint,read,hnone]
    change colour (stamp d _ (0,0)) = none
    simp [stamp,colour]
  intro v i ha hb'
  change Y.head i.val = P.B.parent v.val at hb'
  unfold t
  rw [←hb',←ha,shade,tint,read,Y.eq_live,he,low_eq]
  exact index_eq (Y.edge i)

theorem protected_stage (h : Recorded d C) (hs : Dispatch.Prepared hint d C o x s q)
    (hm : (marks q.1).isEmpty = false) :
    ∃ r, q.2.1 = name d C r ∧ Ear.SingleRoot (prescribed C.packing) (partSet d C q.1.1) r ∧
      (Ear.Layer.Cross (prescribed C.packing) (partSet d C q.1.1) →
        Ear.SingleRoot (Separation.graph C.exterior) (partSet d C q.1.1) r) ∧
      ∃ (P : Dispatch.PlanFor hint d C o r q.1) (U J : Type) (_ : Fintype U) (_ : Fintype J)
        (Y : Ear.Layer.Frame P U J),
        Nonempty (Ear.Layer.Guarded C.rail (numbering d C) Y) ∧ Encodes d q Y := by
  obtain ⟨r,he,hr,hc,ha⟩ := hs.rooted
  obtain ⟨P,hp,_,ht⟩ := ha hm
  exact ⟨r,he,hr,hc,P,protect h hs.spec he P hp ht⟩

end
end Poly.Layout.Mark
