import Poly.RingRunRootShape
import Poly.RingRunTriple
import Poly.Combined

/-! # Choosing an anchor to remove a unique problematic member

The machine tries every root. If there is only one exceptional
member, it suffices to use it as a root. A residual root necessarily
contains two disjoint red rings, each with cubic corners, and has no
packing edge leaving the member.
-/
namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input Gap Gap.Ear Gap.Contraction Gap.Ear.Wiring Finset
open Poly.Layout Poly.Layout.Dispatch Poly.Trim
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
    {X : Wiring C.packing G} {k r : C.Piece}

def Trouble (C : Cover G) (k : C.Piece) := C.Ordinary k ∨ Mandate.Critical C k

def Multiple (C : Cover G) :=
  ∃ i j : C.Piece, i ≠ j ∧ Trouble C i ∧ Trouble C j

def RingObstruction (C : Cover G) :=
  Multiple C ∨ ∃ k, Trouble C k ∧ IsolatedRing C k

theorem root_reduction (h : Recorded d C) (hg : TwoConnected G)
    (hn : 3 ≤ Fintype.card (Fin n)) (r : C.Piece) :
    (∀ k, ¬ Leaves d C (layout (job d C r)) r k) ∨
      (Trouble C r ∧ IsolatedRing C r) ∨ ∃ k, k ≠ r ∧ Trouble C k := by
  obtain ⟨X,hw,hr,he,ha,hl,hb,_,hx⟩ := Mandate.outcome h hg hn r
  have hm : Normal X r := ⟨hr,he,ha,hl,fun k hk => hb.1 k (by simp [hk])⟩
  apply or_iff_not_imp_left.mpr
  intro hh
  push Not at hh
  obtain ⟨k,hk⟩ := hh
  have hs := hx k hk
  have ht : Trouble C k := by
    by_cases ho : C.Ordinary k
    · exact .inl ho
    exact .inr (ring_shape hs ho).1
  by_cases he : k = r
  · subst k
    exact .inl ⟨ht,(root_shape hm hs).1⟩
  exact .inr ⟨k,he,ht⟩

theorem resolve_unique (h : Recorded d C) (hg : TwoConnected G)
    (hn : 3 ≤ Fintype.card (Fin n)) (hx : ¬ RingObstruction C) : Resolved C d := by
  by_cases ht : ∃ i, Trouble C i
  · obtain ⟨r,hr⟩ := ht
    refine ⟨r,?_⟩
    rcases root_reduction h hg hn r with hr'|hh|⟨k,hk,ht⟩
    · exact hr'
    · exact (hx (.inr ⟨r,hh⟩)).elim
    exact (hx (.inl ⟨k,r,hk,ht,hr⟩)).elim
  have hn' : 0 < n := by simpa using (show 0 < Fintype.card (Fin n) by omega)
  let r := C.owner ⟨0,hn'⟩
  refine ⟨r,?_⟩
  rcases root_reduction h hg hn r with hr|hh|⟨k,_,hk⟩
  · exact hr
  · exact (ht ⟨r,hh.1⟩).elim
  exact (ht ⟨k,hk⟩).elim

theorem unique_block (h : Recorded d C) (hg : TwoConnected G)
    (hn : 3 ≤ Fintype.card (Fin n)) (hx : ¬ RingObstruction C) :
    Repair.Bounds C (Combined.extra (graphInput G,d)) :=
  Combined.good hg hn h (.inl (.inr (Funded.of_resolved (resolve_unique h hg hn hx))))

theorem short_member (hs : (fiber k).card ≤ 5) : ¬ IsolatedRing C k := by
  rintro ⟨_,_,_,_,_,h₆,_⟩
  have hh := h₆.trans (card_le_univ (corners C k))
  rw [Fintype.card_coe] at hh
  omega

theorem exposed_member {i j : Fin n} (hi : i ∈ fiber k) (hj : j ∉ fiber k)
    (h : C.packing.Adj i j) : ¬ IsolatedRing C k := fun hh => hj (hh.2.2.1 i hi j h)

end Poly.Layout.Physical
