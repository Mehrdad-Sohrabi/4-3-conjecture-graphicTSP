import Poly.SectorSettle
import Poly.SectorLeaf
import Poly.SectorDiscount

namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime Gap.Links Gap.Labelled Gap.Circle.Stem
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r k : C.Piece}
    {v : Fin n} {S : List ℕ} {T : Rows} {P : Fin n → Finset X.Wire}
    {L : ∀ k, Option (X.Pivot k)}

open Poly.Kernel Poly.Outer.Direct Poly.Weave Poly.Repair ArmPay

variable {f : Desk → Station} {g : Job × Solution → Rows} {l : Coupling.Law (List Bool)}
    {Q : Fin n → Finset X.Wire}

open Gap.Assembly Poly.Weave.Wide.Patched
variable {h : Recorded d C} {hw : Written d C X w} {U D E : List ℕ} {z : ℝ}
  {Z R : Finset (Fin n)} {x y : ↥Z} {i j : X.Wire} {s : Sheet} {W : List Sheet}


theorem SheetSpec.leaf (hs : SheetSpec h hw k Z x y i j s) :
    LeafSheetSpec h hw k Z x y i j s :=
  ⟨hs.sub,fun _ hv _ => hs.quiet _ hv,hs.distinct,hs.diff,hs.cut,hs.left,hs.right,
    hs.verts,hs.first,hs.second,hs.outside,hs.physical,hs.odd,hs.bound⟩

theorem win_from_sheet {J : Type} [Fintype J] [DecidableEq J] {a b A B : J → Fin n}
    {F : Fin n → ℕ} {K : Fin n → Finset J} {Y : Idx l → J → Bool}
    (hs : LeafSheetSpec h hw k Z x y i j s)
    (ha : Mandate.Oriented G a b A B (fiber k) R F X.level K (weight l) Y)
    (hp : Mandate.Passage A B Z R F K Y)
    (he : ∀ t v, Even ((inc X.a X.b v).filter fun e => (encoding h hw).row l t e).card)
    (hm : ∀ t v, Accounts.marks A B Z (Y t) v =
      Accounts.marks X.a X.b Z ((encoding h hw).row l t) v)
    (hi : (∑ t, if (encoding h hw).row l t i then weight l t else 0) = 2 / 3) :
    Mandate.Win G A B (fiber k) R F X.level K (weight l) Y (Hybrid.state l) s := by

  let signal := fun t => (encoding h hw).row l t i
  let m := fun t => s.state Z (signal t)
  have hd (t : Idx l) (N : Piece (Fin n)) :
      increment s (Hybrid.state l t) N = Mandate.difference Z (m t) N := by
    funext u v
    simp only [increment,hs.first,hs.verts,Mandate.difference]
    split
    · rename_i hv
      simp only [Blocks.extend,hv.1,hv.2,dite_true]
      rfl
    rfl
  refine ⟨Z,hs.sub,hs.verts,?_⟩
  simp only [hd]
  refine ha.rebate hs.sub hp m (fun t => (hs.physical _).symm) ?_ ?_
    (fun t => (hs.physical _).conn) (hs.price ha.law.prob signal hi)
  · exact fun t u v hne => (hs.physical _).supp _ _ (fun hj => hne (C.packing_host hj))
  intro t v
  rw [hm,Nat.even_add,← not_iff_not,Nat.not_even_iff_odd,Nat.not_even_iff_odd]
  exact hs.parity _ (he t) v

end Poly.Layout.Physical.Remote
