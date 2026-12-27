import Poly.RedRunLeafPlan
import Poly.RedRunLeafWinner
import Poly.QuietLeafPass

namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime Gap.Links Gap.Labelled Gap.Circle.Stem
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r k : C.Piece}
    {v : Fin n} {S : List ℕ} {T : Rows} {P : Fin n → Finset X.Wire}
    {p q c x : ↥(fiber k)} {s : Weave.Trio}
open Poly.Kernel Poly.Outer.Direct Poly.Weave Poly.Repair ArmPay Gap.Source Gap.Slots Gap.Shore


open Mandate.Staged

theorem leaf_bid (h : Recorded d C) (hw : Written d C X w) (ho : Downward X)
    (hn : 3 ≤ (fiber k).card) (hu : RedDepart X r k p q) (hne : p ≠ q)
    (hl : RedLeaf X k p q) :
    canLeaf (job d C r) w (name d C k) = true := by
  have hk := (hu.2.2.resolve_left hne).2.2.2.2
  obtain ⟨z,hz,u,hu',Z,x,y,i,j,hs,hpass⟩ := leaf_winner h hw ho hn hu hne hl
  obtain ⟨P,hP,A,B,hb⟩ := leaf_draft h hw ho hk hz
  have htest := (checkedLeafPass_iff (s:=u) h hw ho hP hb).mpr ⟨Z,x,y,i,j,hs,hpass P A B hb⟩
  have hm : (z,u) ∈ LeafSearch.bids checkedLeafPass (job d C r) w (name d C k) :=
    LeafSearch.member.mpr ⟨hz,hu',htest⟩
  change (name d C k != name d C r &&
    !(LeafSearch.bids checkedLeafPass (job d C r) w (name d C k)).isEmpty) = true
  rw [Bool.and_eq_true,bne_iff_ne,(name_inj h).ne_iff,Bool.not_eq_true',List.isEmpty_eq_false_iff]
  exact ⟨hk,List.ne_nil_of_mem hm⟩

theorem leaf_award (h : Recorded d C) (hw : Written d C X w) (ho : Downward X)
    (hx : canLeaf (job d C r) w (name d C k) = true) :
    ∃ P, Outer.Requests (encoding h hw) (leafRows (job d C r) w (name d C k)) P ∧
      ∃ (Z : Finset (Fin n)) (x y : ↥Z) (i j : X.Wire),
        LeafSheetSpec h hw k Z x y i j (leafAward (job d C r) w (name d C k)) ∧
        ∃ F A B, LeafWork X r k F P A B ∧ LeafPass Z x.val y.val i j P A B := by
  let e := LeafSearch.result checkedLeafPass (job d C r) w (name d C k)
  change (name d C k != name d C r &&
    !(LeafSearch.bids checkedLeafPass (job d C r) w (name d C k)).isEmpty) = true at hx
  rw [Bool.and_eq_true,bne_iff_ne,(name_inj h).ne_iff,Bool.not_eq_true',List.isEmpty_eq_false_iff] at hx
  have hm : e ∈ LeafSearch.bids checkedLeafPass (job d C r) w (name d C k) :=
    head_witness _ (List.length_pos_iff_exists_mem.mp (List.length_pos_iff.mpr hx.2))
  obtain ⟨hz,_,ht⟩ := LeafSearch.member.mp hm
  obtain ⟨P,hP,A,B,hb⟩ := leaf_draft h hw ho hx.1 hz
  obtain ⟨Z,x,y,i,j,hs,hpass⟩ := (checkedLeafPass_iff h hw ho hP hb).mp ht
  exact ⟨P,hP,Z,x,y,i,j,hs,_,A,B,hb,hpass⟩

end Poly.Layout.Physical.Remote
