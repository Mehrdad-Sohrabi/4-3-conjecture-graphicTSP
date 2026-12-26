import Gap.EarMultiThrough
import Gap.AccountsPrunedClass

/-! # Local bounds without any hypothesis on the quotient graph

An extra charge can occur on a paid triangle only if it is a cut
vertex on the retained tree. The argument applies to singleton trunks
and retains distinct physical labels on every parallel pair.
-/
noncomputable section
namespace Gap.Cover
open Finset Ear Ear.Wiring Links Labelled Contraction Accounts
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
   {C : Cover G} {P : Plan C.packing G} {X : Wiring C.packing G}
   {T : Finset C.Piece} {k : C.Piece}

structure Reached (C : Cover G) (P : Plan C.packing G) (X : Wiring C.packing G)
    (T : Finset C.Piece) : Prop extends C.Trunk P X T where
  useful : C.TrunkNoncut P X
  distinct : ∀ k ∈ T, ¬C.Ordinary k → ¬Contraction.Plain k → X.Separate k

theorem reach (C : Cover G) (hg : TwoConnected G) (hn : 3 ≤ Fintype.card V)
    (P : Plan C.packing G) : ∃ X : Wiring C.packing G, ∃ T, C.Reached P X T := by
  obtain ⟨X,T,h,hu,_,_,ht,hc⟩ := C.pruned_host hg hn P
  exact ⟨X,T,h,hu,X.separate_timed ht hc⟩

def cutTax (C : Cover G) (P : Plan C.packing G) (k : C.Piece) : ℕ :=
  if ¬ C.RingMember k ∧ ¬ Contraction.Plain k ∧ (fiber k).card = 3 ∧ k ≠ P.tree.root ∧
      P.tree.Kept C.mandatory k ∧ ¬Contraction.Noncut (Contraction.graph C.packing G) k
    then 2 - C.allowance k else 0

def hostTax (C : Cover G) (P : Plan C.packing G) (k : C.Piece) : ℕ :=
  C.trunkTax P k + C.cutTax P k

namespace Reached

lemma open_counts (h : C.Reached P X T) (hne : k ≠ P.tree.root)
    (ht : k ∉ T.filter C.Ordinary) :
    X.Down k ∧ 1 ≤ (X.outs k).card ∧ (X.outs k).card ≤ 2 := by
  by_cases hm : k ∈ T
  · exact h.classified.2 _ hm (fun ho => ht (mem_filter.mpr ⟨hm,ho⟩))
  exact ⟨h.down k hm,h.counts k hm hne⟩

lemma pair_kept (h : C.Reached P X T) (ht : k ∉ T) (hc : (X.outs k).card = 2) :
    P.tree.Kept C.mandatory k := by
  by_contra hh
  have := h.remote k ht hh
  omega

lemma noncut_pair (h : C.Reached P X T) (ht : k ∉ T) (hne : k ≠ P.tree.root)
    (hp : ¬Contraction.Plain k) (hn : ¬C.RingMember k) (hc : (X.outs k).card = 2)
    (hu : Contraction.Noncut (Contraction.graph C.packing G) k) : X.Through k := by
  let i : C.TrunkV P := ⟨_,h.pair_kept ht hc⟩
  have hi : i ≠ (C.trunk P).root := fun h => hne (congrArg Subtype.val h)
  apply h.useful i hi _ hu
  by_contra hh
  rcases C.trunk_leaf P i hi hh with h|h
  · exact hp h.1
  exact hn h.1

lemma paid_cycle (h : C.Reached P X T) (hne : k ≠ P.tree.root)
    (hp : ¬Contraction.Plain k) (hn : ¬C.RingMember k) (ho : ¬ C.Ordinary k) :
    X.pay k (base k + 2 * (C.allowance k + C.hostTax P k : ℕ)) := by
  have hcl := C.cycle_piece hp hn
  have hh := C.paid_allowance (A:=k) (fun hd => ho ⟨hcl,hd,C.ordinary _ hcl hd⟩)
  have inflate (h : X.pay k (base k + 2)) :
      X.pay k (base k + 2 * (C.allowance k + C.hostTax P k : ℕ)) := by
    have h1 : (1 : ℝ) ≤ ((C.allowance k + C.hostTax P k : ℕ) : ℝ) := by exact_mod_cast (show
      1 ≤ C.allowance k + C.hostTax P k by omega)
    exact h.mono (by linarith)
  by_cases ht : k ∈ T
  · obtain ⟨hd,hl,hu⟩ := h.classified.2 _ ht ho
    exact inflate (X.cycle_one k hn hp hd hl hu (h.distinct k ht ho hp))
  obtain ⟨hl,hu⟩ := h.counts k ht hne
  rcases X.together_or_separate k hu with hs|⟨v,hv,hv'⟩
  · exact inflate (X.cycle_one k hn hp (h.down k ht) hl hu hs)
  by_cases hc : Contraction.Noncut (Contraction.graph C.packing G) k
  · exact inflate (X.together_light hp (h.down k ht) hv' (h.noncut_pair ht hne hp hn hv'.1 hc) hv)
  apply GateCan.mono (X.open_price _ ho (h.down k ht) hl hu)
  gcongr
  unfold extra
  rw [ite_eq_right ho,ite_eq_right hp]
  by_cases hs : (fiber k).card = 3
  · have hcost : C.cutTax P k = 2 - C.allowance k := ite_eq_left ⟨hn,hp,hs,hne,h.pair_kept ht hv'.1,hc⟩
    rw [hostTax,hcost]
    split <;> omega
  have hq : C.circlePart k := by
    refine ⟨?_,by have := Ear.Wiring.three k hp; omega⟩
    intro i hi
    have he : C.owner i = k := mem_fiber.mp hi
    have hw := C.noncorner (i:=i) (he.symm ▸ hp) (fun h => hn ⟨i,he,h⟩)
    rw [hw.2,hw.1]
  rw [ite_eq_left hq]
  omega

end Reached
end Gap.Cover
