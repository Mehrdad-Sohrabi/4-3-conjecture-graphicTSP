import Poly.RedRunStageSpec
import Poly.RedRunSplitSkip

/-! # Reading the pruned graph and its enlarged interior components -/
namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime Gap.Links Gap.Labelled Gap.Circle.Stem
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r k : C.Piece}
    {v : Fin n} {S : List ℕ} {T : Rows} {P : Fin n → Finset X.Wire}
    {p q c x : ↥(fiber k)} {s : Weave.Trio}
open Poly.Kernel Poly.Outer.Direct Poly.Weave Poly.Repair ArmPay Gap.Source Gap.Slots Gap.Shore


theorem stage_read (h : Recorded d C) (hw : Written d C X w) (ho : Downward X)
    (r k : C.Piece) (s : Trio) :
    let D := localDrop (job d C r) w (name d C k) s
    let H := Outer.Pruned.shrink (graph (graphInput G,d) w.1) D
    Read (fun i => i.val.val) (row (fibers d) (name d C k)) (Mandate.adjacency H)
      (subGraph d C k s) := by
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
  rw [←he]
  exact (liveTape h hw D).induced_read (liveFits h hw ho k D).names

theorem enlarge {V : Type} [Fintype V] [DecidableEq V] {G J : SimpleGraph V} {U : Finset V}
    {p q c : V} (hu : Slice J p q U) (hc : c ∈ U) (hj : J ≤ G) :
    ∃ W, Slice G p q W ∧ U ⊆ W := by
  obtain ⟨W,hw,hcw⟩ := Slice.exists_of_inner G (hu.inside _ hc)
  refine ⟨W,hw,?_⟩
  intro i hi
  exact (hu.connected (· ∈ W) (fun i hi j hj' e =>
    ⟨fun h => hw.closed _ h _ (hu.inside _ hj') (hj e),
     fun h => hw.closed _ h _ (hu.inside _ hi) (hj e.symm)⟩) _ hc _ hi).mp hcw

theorem stage_split_support (h : Recorded d C) (hs : RedSplit X k p q) :
    ∃ s ∈ skips3 (room (graphInput G,d) (name d C k)),
      Cut.Strong (cut3 (room (graphInput G,d) (name d C k)) s) 2 ∧
      ∃ c x, RedCandidate X k p q c ∧ RedCandidate X k p q x ∧
        (neigh (subGraph d C k s) c).card = 2 ∧ (neigh (subGraph d C k s) x).card = 2 ∧
        ∃ U Y, Slice (subGraph d C k s) p q U ∧ c ∈ U ∧
          Slice (subGraph d C k s) p q Y ∧ x ∈ Y ∧ (U = Y ∨ Disjoint U Y) ∧
          (neigh (subGraph d C k s) q \ (U ∪ Y)).card ≤ 1 := by
  obtain ⟨J,hj,hb,U,hu,⟨c,hc,hact,h₂⟩,hopt⟩ := hs
  have h₁ := hu.inside _ hc
  have extra : ∃ Y, Slice J p q Y ∧ (∃ x ∈ Y, X.Active k x.val ∧ (neigh J x).card = 2) ∧
      (neigh J q \ (U ∪ Y)).card = 1 := by
    rcases hopt with hh|⟨Y,hY,_,hx,hh⟩
    · exact ⟨U,hu,⟨c,hc,hact,h₂⟩,by simpa using hh⟩
    exact ⟨Y,hY,hx,hh⟩
  obtain ⟨Y,hy,⟨x,hx,hx',hx₂⟩,ha⟩ := extra
  obtain ⟨s,hs,hstrong,hle,dc,dx,he⟩ := split_skip h hj hb h₂ hx₂ h₁.2
  obtain ⟨A,hA,hua⟩ := enlarge hu hc hle
  obtain ⟨B,hB,hyb⟩ := enlarge hy hx hle
  have h₁' := hy.inside _ hx
  refine ⟨s,hs,hstrong,c,x,⟨h₁.1,h₁.2,hact⟩,⟨h₁'.1,h₁'.2,hx'⟩,dc,dx,
    A,B,hA,hua hc,hB,hyb hx,?_,?_⟩
  · by_cases hh : Disjoint A B
    · exact .inr hh
    left
    obtain ⟨i,hi,hi'⟩ := not_disjoint_iff.mp hh
    exact Subset.antisymm
      (fun j hj => of_not_not fun h => hh ((hB.separate hA hj h).symm))
      (fun j hj => of_not_not fun h => hh (hA.separate hB hj h))
  rw [he,←ha]
  exact card_le_card (sdiff_subset_sdiff (Subset.refl _) (union_subset_union hua hyb))

end Poly.Layout.Physical.Remote
