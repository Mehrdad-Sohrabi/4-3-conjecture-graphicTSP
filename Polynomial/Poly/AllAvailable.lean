import Poly.AllOptions
import Poly.SheetOfferResult
import Poly.RedRunLeafPrize
import Poly.RedRunComplete
import Poly.RedRunStageBid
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

open Poly.Unlock Poly.Unlock.Seam Poly.Unlock.Register Poly.Block Gap.Slots
variable {p q : ↥(fiber k)}

namespace All

set_option maxHeartbeats 1000000 in
theorem available (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (_hl : Leaves d C w r k) (ha : Mandate.Remaining X r k) (ho : ¬C.Ordinary k)
    (hs : 3 ≤ (activeVertices X k).card) :
    options (job d C r) w (name d C k) ≠ [] := by
  have hd := Physical.down hm.1 hm.2.1
  have hn := nonplain_ring k (ring_shape ha ho).1.1
  have h₃ := Gap.Ear.Wiring.three k hn
  obtain ⟨p,q,hu⟩ := red_complete hm ha ho hs
  have main {p q : ↥(fiber k)} (h₀ : ExitShape X r k p q) (hr : RedOptions X k p q) :
      options (job d C r) w (name d C k) ≠ [] := by
    obtain ⟨s,hs',hy,L,hL,hv,ht⟩ := sheets_from_options h hw hd h₀ hr
    apply List.ne_nil_of_mem (a:=(s,0,L))
    exact (options_iff h).mpr ⟨hs',.inl ⟨rfl,hy,ht,hL,hv⟩⟩
  by_cases he : p = q
  · subst q
    apply main hu.1
    apply red_common_options hm ha ho hs
    intro e he
    by_contra hne
    have hv := (mem_filter.mp he).2.1
    have hh := hu.1.alone (X.a e) hv hne hne
    rw [red_exit_filter X hv] at hh
    have hm : e ∈ (X.outs k).filter fun t => X.a t = X.a e := mem_filter.mpr ⟨he,rfl⟩
    rw [hh] at hm
    exact notMem_empty e hm
  obtain ⟨_,_,_,hq,hk⟩ := hu.2.2.resolve_left he
  rcases hu.2.1 with (hr|hr|hr)|hr
  · exact main hu.1 hr
  · obtain ⟨s,hs',hy,L,hL,hv,ht⟩ := sheets_from_sinks h hw hd (hm.2.2.2.1 k) hu.1 hq hk hr
    apply List.ne_nil_of_mem (a:=(s,1,L))
    exact (options_iff h).mpr ⟨hs',.inr (.inl ⟨rfl,hy,ht,hL,hv⟩)⟩
  · obtain ⟨s,hs',hy,hcan⟩ := stage_split h hw hd h₃ hu he hr
    apply List.ne_nil_of_mem (a:=((s,2,[]) : Offer))
    exact (options_iff h).mpr ⟨hs',.inr (.inr (.inl ⟨rfl,hy,hcan,rfl⟩))⟩
  let H := room (graphInput G,d) (name d C k)
  let s := keepStage H
  have ht := List.mem_range.mpr (Nat.lt_succ_self H.edges.length)
  have hs' : s ∈ skips3 H := Weave.installed ht ht ht
  have hy : Cut.Strong (cut3 H s) 2 := by
    apply (sub_strong h k s).mpr
    rw [show subGraph d C k s = Contraction.inside k from stage_whole h k]
    exact X.internal_connected k hn
  have hcan := leaf_bid h hw hd h₃ hu he hr
  apply List.ne_nil_of_mem (a:=((s,3,[]) : Offer))
  exact (options_iff h).mpr ⟨hs',.inr (.inr (.inr ⟨rfl,hy,hcan,rfl,rfl⟩))⟩

end All
end Poly.Layout.Physical.Remote
