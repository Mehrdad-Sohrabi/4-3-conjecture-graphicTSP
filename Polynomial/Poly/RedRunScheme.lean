import Poly.RedRunLeaf

/-! # A complete menu of structural choices at two distinct departures -/
namespace Poly.Layout.Physical
open Finset Gap Gap.Ear Gap.Contraction Gap.Ear.Wiring Gap.Adaptive Gap.Shore Gap.Slots
open Poly.Unlock Gap.Source
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {X : Wiring C.packing G}
  {k r : C.Piece} {p q t c : ↥(fiber k)} {S : Finset ↥(fiber k)}


def RedLeaf (X : Wiring C.packing G) (k : C.Piece) (p q : ↥(fiber k)) :=
  ∃ c x Y, RedCandidate X k p q c ∧ p ∉ Y ∧ (∀ i ∈ Y, ¬ X.Active k i.val) ∧
    Leaf (Contraction.inside k) q c x Y ∧
    Shore.d (Contraction.inside k) (insert q Y) = 2 ∧
    ∀ {m : ℕ} (e : Fin m ≃ ↥(fiber k)) {A : Trim.Rows},
      Trim.Codes A ((Contraction.inside k).comap e) →
      Detached.Realized e (Contraction.inside k) (insert q Y) (Detached.list A)

def RedScheme (X : Wiring C.packing G) (k : C.Piece) (p q : ↥(fiber k)) :=
  RedWays X k p q ∨ RedLeaf X k p q

def RedChoice (X : Wiring C.packing G) (k : C.Piece) (p q : ↥(fiber k)) :=
  RedScheme X k p q ∨ ((neigh (Contraction.inside k) p).card = 3 ∧ RedScheme X k q p)

theorem red_choice_run (hne : p ≠ q)
    (h : RedPlan.Run (Contraction.inside k) (fun i => X.Active k i.val) p q) :
    RedChoice X k p q :=
  (red_run_rate hne h).imp Or.inl (fun hh => ⟨hh.1,.inl hh.2⟩)

theorem red_choice_flat (hr : C.RingMember k) (he : ¬C.Exceptional k)
    (hf : X.EffectiveCorners k) (hne : p ≠ q) (hc : RedCandidate X k p q c)
    (hh : ¬∃ S, p ∉ S ∧ q ∉ S ∧ Rich (Contraction.inside k) S) :
    RedChoice X k p q := by
  have hn := nonplain_ring k hr
  have hd := (show Subcubic C.packing from C.subcubic).part (fiber k)
  have hb := X.internal_connected k hn
  have hg : Components (Contraction.inside k) p q (corners C k) (fun i => X.Active k i.val) := by
    refine ⟨hne,hb,hd,ring_pair hn,fun i hi => X.active_corners hf i (mem_filter.mp hi).2,?_⟩
    intro S hp hq i hi h₃
    have hl := hb S i (mem_univ _) hi p (mem_univ _) hp
    exact Nat.lt_of_le_of_ne hl fun h => hh ⟨S,hp,hq,h.symm,i,hi,h₃⟩
  by_cases ht : RedPlan.Run (Contraction.inside k) (fun i => X.Active k i.val) p q
  · exact red_choice_run hne ht
  obtain ⟨x,s,Y,hy⟩ := RedPlan.remnant hg (c:=c) ⟨hc.1,hc.2.1⟩ hc.2.2 ht
  have hL := RedPlan.remnant_leaf hy hg hc.2.2 ht
  have hi := RedPlan.leaf_size hy hL
  have hs := ring_triangle hr he
  rcases hy.terminal with rfl|rfl
  · exact .inr ⟨hy.cubic,.inr ⟨c,x,Y,⟨hc.2.1,hc.1,hc.2.2⟩,
      fun h => (hy.branch.inside _ h).2 rfl,hy.inactive,hL,hi,fun {_} e {_} hA =>
      RedPlan.leaf_table hy hg hs hL e hA⟩⟩
  exact .inl (.inr ⟨c,x,Y,hc,fun h => (hy.branch.inside _ h).1 rfl,hy.inactive,hL,hi,
    fun {_} e {_} hA => RedPlan.leaf_table hy hg hs hL e hA⟩)

end Poly.Layout.Physical
