import Poly.SortedDivide

/-! # Simultaneous registration on an arbitrary subset of members -/
namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Gap.Missing Gap.Accounts Poly.Outer.Direct Poly.Layout Poly.Repair Dispatch Trim
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r : C.Piece}
    {k : C.Piece} {P : Fin n → Finset X.Wire}

def SafeAt (X : Wiring C.packing G) (P : Fin n → Finset X.Wire) (k : C.Piece) :=
  ∀ v ∈ fiber k, (P v).Nonempty →
    P v ⊆ Gap.Labelled.inc X.a X.b v ∧ Gap.Circle.Stem.Safe X.a X.b v (fun e => decide (e ∈ P v))

def GateAt (X : Wiring C.packing G) (P : Fin n → Finset X.Wire) (k : C.Piece) :=
  ∀ v ∈ fiber k, Mandate.Best X.a X.b v (exitsAt X v) (P v)

theorem GateAt.safe (hh : GateAt X P k) : SafeAt X P k := by
  intro v hv hne
  obtain ⟨_,ht,he⟩ := (hh v hv).sound hne
  exact ⟨fun i hi => mem_filter.mpr ⟨mem_univ _,.inl (mem_filter.mp (ht hi)).2.1⟩,he⟩

theorem GateAt.held (hh : GateAt X P k) : Held X P k ↔ CanHold X k := by
  constructor
  · rintro ⟨i,hi,hc,_⟩
    exact ⟨i,hi,P i,(hh i hi).sound (card_pos.mp (by omega))⟩
  rintro ⟨i,hi,hT⟩
  obtain ⟨hc,hs,_⟩ := (hh i hi).sound ((hh i hi).finds hT)
  refine ⟨i,hi,hc,?_⟩
  intro e he
  obtain ⟨ha,hb⟩ := (mem_filter.mp (hs he)).2
  refine mem_filter.mpr ⟨mem_univ _,ha.symm ▸ hi,?_⟩
  intro hi'
  exact hb.ne (X.level_eq k hi' hi)

end Poly.Layout.Physical
