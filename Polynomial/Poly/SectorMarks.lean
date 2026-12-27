import Poly.SectorSheet
import Poly.TrimBonusOrder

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


variable {F : Fin n → ℕ} {A B : Kept h hw D → Fin n}
  {K : Fin n → Finset (Kept h hw D)}

noncomputable def liveFlags (h : Recorded d C) (hw : Written d C X w) (D : List ℕ)
    (l : Coupling.Law (List Bool)) (t : Idx l) (e : Kept h hw D) :=
  (encoding h hw).row l t e.val

theorem live_marks (hz : Outer.Pruned.Spec (encoding h hw) E P l)
    (hsu : ∀ e, ((encoding h hw).idx e).val ∈ D → ((encoding h hw).idx e).val ∈ E)
    (hf : Flip (leftAt X (fun e => ((encoding h hw).idx e).val ∉ D))
      (rightAt X (fun e => ((encoding h hw).idx e).val ∉ D)) A B (fiber k))
    (t : Idx l) (v : Fin n) :
    Accounts.marks A B Z (liveFlags h hw D l t) v =
      Accounts.marks X.a X.b Z ((encoding h hw).row l t) v := by
  unfold Accounts.marks
  rw [Accounts.inner_flip hf]
  symm
  apply partial_count hz hsu t
  intro e
  simp [leftAt,rightAt,Missing.inner,Labelled.inc]

theorem all_even (hz : Outer.Pruned.Spec (encoding h hw) E P l) (t : Idx l) (v : Fin n) :
    Even ((inc X.a X.b v).filter fun e => (encoding h hw).row l t e).card := by
  rw [← (order_independent X).at_site]
  exact hz.even t v

theorem live_cut (hs : SheetSpec h hw k Z x y i j s)
    (hf : Flip (leftAt X (fun e => ((encoding h hw).idx e).val ∉ D))
      (rightAt X (fun e => ((encoding h hw).idx e).val ∉ D)) A B (fiber k)) :
    (Accounts.crosses A B (fiber k) Z).card ≤ 2 := by
  rw [cross_flip hf,← card_pair hs.diff,← hs.cut]
  apply card_le_card_of_injOn (fun e => e.val)
  · intro e he
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2⟩
  exact fun _ _ _ _ he => Subtype.ext he

end Poly.Layout.Physical.Remote
