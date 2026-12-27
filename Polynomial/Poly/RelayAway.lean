import Poly.RelayRead

namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime Gap.Links Gap.Labelled Gap.Circle.Stem
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r k : C.Piece}
    {v : Fin n} {S : List ℕ} {T : Rows} {P : Fin n → Finset X.Wire}
    {L : ∀ k, Option (X.Pivot k)}

attribute [local instance 2500] SetLike.instFintype

theorem avoids (h : Recorded d C) (hw : Written d C X w) (ho : Downward X)
    {i j : C.Piece} (hi : i ≠ k) :
    name d C j ∈ component (quotient (graphInput G,d) w) (avoid (pieces d) (name d C k))
      (name d C i) ↔ X.Away k i j := by
  let D := read_quotient h hw ho
  let I := name d C
  let S := avoid (pieces d) (I k)
  let R := component (quotient (graphInput G,d) w) S (I i)
  let F := baseEnds X
  have ha (u : C.Piece) : u ∈ decode I S ↔ u ≠ k := in_decode.trans (D.avoiding u k)
  constructor
  · intro hm T ht
    exact D.propagate (s:=S) List.filter_sublist.subset (fun x => i ∈ T ↔ x ∈ T) Iff.rfl
      (by
        rintro u hu t ht' ⟨_,e,hj⟩ hh
        change (F.a e = u ∧ F.b e = t) ∨ (F.a e = t ∧ F.b e = u) at hj
        rcases hj with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact hh.trans (ht e ((ha _).mp hu) ((ha _).mp ht'))
        exact hh.trans (ht e ((ha _).mp ht') ((ha _).mp hu)).symm) hm
  intro ht
  have hc (e) (a : F.a e ≠ k) (b : F.b e ≠ k) :
      F.a e ∈ decode I R ↔ F.b e ∈ decode I R := by
    have hne : F.a e ≠ F.b e := by
      have hp := (joins_iff (X:=X) e (F.a e) (F.b e)).mp (.inl ⟨rfl,rfl⟩)
      have he : C.owner (X.start e) ≠ C.owner (X.stop e) := X.unequal e
      grind
    have hj : (Separation.graph F).Adj (F.a e) (F.b e) := ⟨hne,e,.inl ⟨rfl,rfl⟩⟩
    simp only [in_decode]
    exact ⟨D.component_step (in_decode.mp ((ha _).mpr b)) hj,
      D.component_step (in_decode.mp ((ha _).mpr a)) hj.symm⟩
  exact in_decode.mp ((ht _ hc).mp (in_decode.mpr (comp_self (in_decode.mp ((ha _).mpr hi)))))

end Poly.Layout.Physical.Remote
