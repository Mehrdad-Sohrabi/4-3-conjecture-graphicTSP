import Gap.AccountsSame
import Gap.AccountsCritical

/-! # Pricing on a tree after pruning all dispensable leaves -/
noncomputable section
namespace Gap.Cover
open Finset Ear Ear.Wiring Links Labelled Contraction Accounts
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
   {C : Cover G} {P : Plan C.packing G} {X : Wiring C.packing G}
   {T : Finset C.Piece} {k : C.Piece}

structure Installed (C : Cover G) (P : Plan C.packing G) (X : Wiring C.packing G)
    (T : Finset C.Piece) : Prop extends C.Trunk P X T where
  useful : C.TrunkUseful P X
  distinct : ∀ k ∈ T, ¬C.Ordinary k → ¬Contraction.Plain k → X.Separate k

theorem install (C : Cover G) (hg : TwoConnected G) (hn : 3 ≤ Fintype.card V)
    (P : Plan C.packing G) [Nontrivial (C.TrunkV P)]
    (hq : TwoConnected (Contraction.graph C.packing G))
    (hs : 3 ≤ Fintype.card C.Piece) :
    ∃ X : Wiring C.packing G, ∃ T, C.Installed P X T := by
  obtain ⟨X,T,h,hu,_,_,ht,hc⟩ := C.pruned_useful hg hn P hq hs
  exact ⟨X,T,h,hu,X.separate_timed ht hc⟩

namespace Installed

lemma root_not (h : C.Installed P X T) : P.tree.root ∉ T := h.kept _ (.inl rfl)

lemma useful_pair (h : C.Installed P X T) (ht : k ∉ T) (hne : k ≠ P.tree.root)
    (hp : ¬Contraction.Plain k) (hn : ¬C.RingMember k) (hc : (X.outs k).card = 2) :
    X.Through k := by
  have hm : P.tree.Kept C.mandatory k := by
    by_contra hh
    have := h.remote k ht hh
    omega
  let i : C.TrunkV P := ⟨_,hm⟩
  have hi : i ≠ (C.trunk P).root := fun h => hne (congrArg Subtype.val h)
  apply h.useful i hi
  by_contra hh
  rcases C.trunk_leaf P i hi hh with h|h
  · exact hp h.1
  exact hn h.1

lemma paid_cycle (h : C.Installed P X T) (hne : k ≠ P.tree.root)
    (hp : ¬Contraction.Plain k) (hn : ¬C.RingMember k) (ho : ¬ C.Ordinary k) :
    X.pay k (base k + 2) := by
  by_cases ht : k ∈ T
  · obtain ⟨hd,hl,hu⟩ := h.classified.2 _ ht ho
    exact X.cycle_one k hn hp hd hl hu (h.distinct k ht ho hp)
  obtain ⟨hl,hu⟩ := h.counts k ht hne
  rcases X.together_or_separate k hu with hs|⟨v,hv,hv'⟩
  · exact X.cycle_one k hn hp (h.down k ht) hl hu hs
  exact X.together_light hp (h.down k ht) hv' (h.useful_pair ht hne hp hn hv'.1) hv

lemma closed_circle (X : Wiring C.packing G) (ho : C.Ordinary k) : C.circlePart k := by
  refine ⟨fun v hv => ?_,C.ordinary_size ho⟩
  exact (X.inner_card k v hv).symm.trans (X.one ho v hv)

end Installed
end Gap.Cover
