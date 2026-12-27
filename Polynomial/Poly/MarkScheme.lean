import Poly.MarkRims

/-! # Applicability of the marked-stage algorithm after an arbitrary valid request -/
namespace Poly.Layout.Mark
open Trim Gap Gap.Contraction Gap.Links GraphicTSP GraphicTSP.PolyTime
open Turing.MultiTapeTM ComputableInPolyTime Finset
open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {hint : Pair} {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
  {o r i j x : C.Piece} {s t : List ℕ} {f : Frame} {q : Result}

noncomputable section

def shade (d : Record) (q : Result) (C : Cover G) (y x : Points d C q.1.2.1) :=
  colour (tint d q.1.2.2.2.2.1 q.2.1 (point d C q.1.2.1 x) (point d C q.1.2.1 y))

theorem other_copy (P : Dispatch.PlanFor hint d C o r q.1)
    (ht : TreeRead (fun i => point d C q.1.2.1 i.val) q.2.2.2 P.T) :
    other q.2.2.2 = point d C q.1.2.1 P.u := by
  unfold other
  rw [show q.2.2.2.1 = point d C q.1.2.1 P.B.root from ht.root]
  rcases P.copies with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rw [h₁,h₂] <;> rfl

theorem shade_read (P : Dispatch.PlanFor hint d C o r q.1)
    (ht : TreeRead (fun i => point d C q.1.2.1 i.val) q.2.2.2 P.T) :
    Siblings (fun i => point d C q.1.2.1 i.val) P.T
      (fun i => shade d q C (P.B.parent i.val) i.val) (paint d q) := by
  intro v z hv hz hp
  exact (classes_spec ht d q.1.2.2.2.2.1 q.2.1 v z hv hz hp).trans colour_inj.eq_iff.symm

theorem bounds_of_tree {V : Type} {I : V → ℕ} {vs : List ℕ} {A : Rows}
    {G : SimpleGraph V} {T : Links.Tree V} {u : V}
    (h : Read I vs A G) (ht : ∀ v, v ≠ T.root → G.Adj v (T.parent v))
    (hu : u ≠ T.root) (hp : T.parent u = T.root) (v : V) :
    I v < A.length := by
  have hn : ∃ w, G.Adj v w := by
    by_cases hv : v = T.root
    · rw [hv,←hp]
      exact ⟨u,(ht _ hu).symm⟩
    exact ⟨_,ht _ hv⟩
  obtain ⟨w,hw⟩ := hn
  have hh := (h.adj v w).mpr hw
  by_contra! he
  simp [row,List.getD_eq_getElem?_getD,List.getElem?_eq_none he] at hh

set_option maxHeartbeats 1200000 in
theorem scheme (hf : Dispatch.Framed hint d C o x s q.1)
    (P : Dispatch.PlanFor hint d C o r q.1)
    (ht : TreeRead (fun i => point d C q.1.2.1 i.val) q.2.2.2 P.T) :
    Presents (point d C q.1.2.1) P.B (Ear.Layer.need (Ear.Wiring.rooted C o))
      (Separation.graph (Dispatch.split hint d C q.1.1 q.1.2.1))
      (fun i => shade d q C (P.B.parent i.val) i.val) P.dummy (augment (d,q)) := by
  let cv : Carved (point d C q.1.2.1) (frameNames q) (frameRows q)
      (Separation.graph (Dispatch.split hint d C q.1.1 q.1.2.1)) q.2.2.2 P.B
      (Ear.Layer.need (Ear.Wiring.rooted C o)) := ⟨hf.rows,ht⟩
  have : Nontrivial (P.B.KeptV (Ear.Layer.need (Ear.Wiring.rooted C o))) :=
    ⟨⟨P.dummy,⟨P.B.root,.inl rfl⟩,fun he => P.apart (congrArg Subtype.val he)⟩⟩
  have hn : 3 ≤ Fintype.card (Points d C q.1.2.1) := by
    obtain ⟨z,_,_⟩ := P.below
    have hpos : 0 < Fintype.card ↥(partSet d C q.1.2.1) := Fintype.card_pos_iff.mpr ⟨z⟩
    change 3 ≤ Fintype.card (Option (Option ↥(partSet d C q.1.2.1)))
    rw [Fintype.card_option,Fintype.card_option]
    omega
  have hr := implement (site:=shade d q C) cv hf.linked.noCut hn P.dummy (shade_read P ht)
    (bounds_of_tree (T:=P.B) hf.rows P.adj P.apart P.parent)
    (fun v _ => P.adj v) P.parent P.copy_child
  change Presents _ _ _ _ _ _ (expand (frameRows q,frameNames q,q.2.2.2,
    directed q.2.2.2 (paint d q) (other q.2.2.2)
      (links (frameRows q) (frameNames q) q.2.2.2)))
  rw [other_copy P ht]
  exact hr

end
end Poly.Layout.Mark
