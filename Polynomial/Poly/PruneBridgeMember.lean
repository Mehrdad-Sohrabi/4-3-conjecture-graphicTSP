import Poly.PruneBridgeStrong
import Poly.PruneLocalEdges
import Poly.TrimLocal

/-! # The surviving internal labels describe the checked room exactly -/
namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input Finset Gap Gap.Ear Gap.Contraction Gap.Slots
open Poly.Layout Dispatch Trim Poly.Layout.Physical Poly.Weave
open Gap.Missing Gap.Labelled
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
    {X : Wiring C.packing G} {w : Solution}

theorem sub_member (h : Recorded d C) (hw : Written d C X w) (r k : C.Piece) (s : Trio)
    (hc : Cut.Strong (cut3 (room (graphInput G,d) (name d C k)) s) 2)
    (hn : 3 ≤ (fiber k).card) :
    let D := localDrop (job d C r) w (name d C k) s
    Separation.Nonseparable (induced (fun e : Kept h hw D => X.a e.val)
      (fun e => X.b e.val) (fiber k)) := by
  let D := localDrop (job d C r) w (name d C k) s
  let F := induced (fun e : Kept h hw D => X.a e.val) (fun e => X.b e.val) (fiber k)
  have he : Separation.graph F = subGraph d C k s := by
    ext x y
    constructor
    · rintro ⟨_,i,hi⟩
      refine (sub_live h hw r k s x y).mpr ⟨i.val.val,i.val.property,?_⟩
      rcases hi with ⟨ha,hb⟩|⟨ha,hb⟩
      · exact .inl ⟨congrArg Subtype.val ha,congrArg Subtype.val hb⟩
      exact .inr ⟨congrArg Subtype.val ha,congrArg Subtype.val hb⟩
    intro hx
    refine ⟨hx.ne,?_⟩
    obtain ⟨i,hi,⟨ha,hb⟩|⟨ha,hb⟩⟩ := (sub_live h hw r k s x y).mp hx
    · exact ⟨⟨⟨i,hi⟩,(show X.a i ∈ fiber k from ha.symm ▸ x.property),(show X.b i ∈ fiber k from hb.symm ▸ y.property)⟩,.inl ⟨Subtype.ext ha,Subtype.ext hb⟩⟩
    exact ⟨⟨⟨i,hi⟩,(show X.a i ∈ fiber k from ha.symm ▸ y.property),(show X.b i ∈ fiber k from hb.symm ▸ x.property)⟩,.inr ⟨Subtype.ext ha,Subtype.ext hb⟩⟩
  have hd := (show Subcubic C.packing from C.subcubic).part (fiber k)
  have h₂ : TwoConnected (Separation.graph F) := by
    rw [he]
    exact Shore.nonseparable ((sub_strong h k s).mp hc) (Shore.down hd (sub_le h k s))
  exact ⟨fun e hh => (X.physical e.val.val).ne (congrArg Subtype.val hh),
    h₂.connected (by rw [Fintype.card_coe];exact hn),h₂⟩

theorem sub_inner (h : Recorded d C) (hw : Written d C X w) (r k : C.Piece) (s : Trio)
    (v : ↥(fiber k)) :
    let D := localDrop (job d C r) w (name d C k) s
    (Missing.inner (fun e : Kept h hw D => X.a e.val) (fun e => X.b e.val) (fiber k) v.val).card =
      (neigh (subGraph d C k s) v).card := by
  let D := localDrop (job d C r) w (name d C k) s
  let S := Missing.inner (fun e : Kept h hw D => X.a e.val) (fun e => X.b e.val) (fiber k) v.val
  have hx (e : Kept h hw D) (he : e ∈ S) :
      ∃ x ∈ neigh (subGraph d C k s) v,
       (X.a e.val = v.val ∧ X.b e.val = x.val) ∨ (X.a e.val = x.val ∧ X.b e.val = v.val) := by
    obtain ⟨hi,ha,hb⟩ := mem_filter.mp he
    rcases (mem_filter.mp hi).2 with h₁|h₁
    · refine ⟨⟨_,hb⟩,mem_neigh.mpr ((sub_live h hw r k s _ _).mpr ?_),.inl ⟨h₁,rfl⟩⟩
      exact ⟨_,e.property,.inl ⟨h₁,rfl⟩⟩
    refine ⟨⟨_,ha⟩,mem_neigh.mpr ((sub_live h hw r k s _ _).mpr ?_),.inr ⟨rfl,h₁⟩⟩
    exact ⟨_,e.property,.inr ⟨rfl,h₁⟩⟩
  choose f hf hpos using hx
  apply card_bij f hf
  · intro e he i hi hh
    apply Subtype.ext
    apply X.unique_inner k (mem_filter.mp he).2.1 (mem_filter.mp he).2.2
      (mem_filter.mp hi).2.1 (mem_filter.mp hi).2.2
    have h₁ := hpos e he
    have h₂ := hpos i hi
    rw [hh] at h₁
    grind
  intro x hx
  have hy := mem_neigh.mp hx
  obtain ⟨i,hi,hh⟩ := (sub_live h hw r k s _ _).mp hy
  let e : Kept h hw D := ⟨i,hi⟩
  have he : e ∈ S := by
    have hv := v.property
    have hx' := x.property
    simp only [S,e,Missing.inner,Labelled.inc,mem_filter,mem_univ,true_and]
    grind
  refine ⟨e,he,Subtype.ext ?_⟩
  have hp := hpos e he
  have hn := Subtype.val_injective.ne hy.ne
  dsimp only [e] at hp ⊢
  grind

end Poly.Layout.Physical.Remote
