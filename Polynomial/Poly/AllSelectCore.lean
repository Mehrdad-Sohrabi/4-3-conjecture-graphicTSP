import Poly.AllTicket
import Poly.TrimSupported
import Poly.TrimRoute
import Poly.PruneLocalEdges

namespace Poly.Layout.Physical.Remote.All
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime Gap.Links Gap.Labelled Gap.Circle.Stem
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r k : C.Piece}
    {v : Fin n} {S : List ℕ} {T : Rows} {P Q : Fin n → Finset X.Wire}
    {L : ∀ k, Option (X.Pivot k)} {h : Recorded d C} {hw : Written d C X w}
    {l : Coupling.Law (List Bool)}
open Poly.Kernel Poly.Outer.Direct Poly.Weave Poly.Repair ArmPay

theorem named (h : Recorded d C) {i : ℕ} (hi : i ∈ pruneEligible (job d C r) w) :
    ∃ k, name d C k = i := by
  apply (mem_pieces h).mp
  exact (List.mem_filter.mp (List.mem_filter.mp (List.mem_filter.mp hi).1).1).1

theorem prune_drop (h : Recorded d C) (hw : Written d C X w) {e : X.Wire}
    (he : ((encoding h hw).idx e).val ∈ allDrops d C w r) :
    C.owner (X.a e) = C.owner (X.b e) ∧ Selected d C w r (C.owner (X.a e)) := by
  obtain ⟨i,hi,hi'⟩ := List.mem_flatMap.mp he
  obtain ⟨k,rfl⟩ := named h hi
  unfold All.selection at hi'
  obtain ⟨ha,hb⟩ := localDrop_inside h hw hi'
  exact ⟨ha.trans hb.symm,by rw [ha];exact hi⟩

theorem drop_inside (h : Recorded d C) (hw : Written d C X w) (r : C.Piece)
    (e : X.Wire) (he : ((encoding h hw).idx e).val ∈ allDrops d C w r) :
    C.owner (X.a e) = C.owner (X.b e) := (All.prune_drop h hw he).1

theorem from_list (h : Recorded d C) (hw : Written d C X w) (hk : Selected d C w r k)
    (e : X.Wire) (he : ((encoding h hw).idx e).val ∈ pickList d C w r k) :
    ((encoding h hw).idx e).val ∈ allDrops d C w r :=
  List.mem_flatMap.mpr ⟨_,hk,he⟩

private theorem localize_flat {A : ℕ → List ℕ} {M : List ℕ} {x i : ℕ}
    (ho : ∀ j ∈ M, x ∈ A j → j = i) (hm : x ∈ M.flatMap A) : x ∈ A i := by
  obtain ⟨j,hj,hx⟩ := List.mem_flatMap.mp hm
  exact ho j hj hx ▸ hx

theorem from_all (h : Recorded d C) (hw : Written d C X w) (_hk : Selected d C w r k)
    (e : X.Wire) (he : X.a e ∈ fiber k ∨ X.b e ∈ fiber k)
    (hm : ((encoding h hw).idx e).val ∈ allDrops d C w r) :
    ((encoding h hw).idx e).val ∈ pickList d C w r k := by
  unfold All.pickList
  refine localize_flat (A:=All.selection (job d C r) w) ?_ hm
  intro i hi hi'
  obtain ⟨t,ht⟩ := named h hi
  rw [← ht] at hi' ⊢
  unfold All.selection at hi'
  obtain ⟨ha,hb⟩ := localDrop_inside h hw hi'
  exact congrArg (name d C) (he.elim
    (fun h => ha.symm.trans (mem_fiber.mp h)) (fun h => hb.symm.trans (mem_fiber.mp h)))

theorem hit_selected (h : Recorded d C) (hw : Written d C X w) :
    HitMember h hw (allDrops d C w r) k → Selected d C w r k := by
  rintro ⟨e,he,rfl⟩
  exact (All.prune_drop h hw he).2

theorem not_pivot (h : Recorded d C) (hw : Written d C X w)
    (hm : Normal X r) (hk : Selected d C w r k) :
    name d C k ∉ targets (job d C r) w := by
  intro hh
  exact ((pruneEligible_iff h hw).mp hk).2.1
    ((targets_iff h hw (down hm.1 hm.2.1) hm.1).mp hh).2.1

theorem surviving (h : Recorded d C) (hw : Written d C X w) (hk : Selected d C w r k)
    (x y : ↥(fiber k)) :
    (subGraph d C k (All.chosen (job d C r) w (name d C k)).1).Adj x y ↔
    ∃ i, ((encoding h hw).idx i).val ∉ allDrops d C w r ∧
      ((X.a i = x.val ∧ X.b i = y.val) ∨ (X.a i = y.val ∧ X.b i = x.val)) := by
  rw [sub_live h hw r]
  constructor
  · rintro ⟨i,hi,he⟩
    have hm : X.a i ∈ fiber k := he.elim
      (fun h' => h'.1.symm ▸ x.property) (fun h' => h'.1.symm ▸ y.property)
    exact ⟨i,mt (All.from_all h hw hk i (.inl hm)) hi,he⟩
  rintro ⟨i,hi,he⟩
  exact ⟨i,mt (All.from_list h hw hk i) hi,he⟩

theorem detour (h : Recorded d C) (hw : Written d C X w) (r : C.Piece)
    (hs : ∀ k, Selected d C w r k →
      Supports X k (subGraph d C k (All.chosen (job d C r) w (name d C k)).1)) :
    Detour h hw (allDrops d C w r) := by
  apply by_supported (All.drop_inside h hw r)
  intro e he
  have hk := (All.prune_drop h hw he).2
  exact ⟨_,hs _ hk,fun x y => (surviving h hw hk x y).mp⟩

end Poly.Layout.Physical.Remote.All
