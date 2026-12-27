import Poly.TrimAssign
import Poly.TrimExit
import Poly.PruneLocalResult
import Poly.PruneBridgeLocal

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

variable {h : Recorded d C} {hw : Written d C X w}

abbrev Selected (d : Record) (C : Cover G) (w : Solution) (r k : C.Piece) :=
  name d C k ∈ pruneNames canTrim (job d C r) w
noncomputable abbrev allDrops (d : Record) (C : Cover G) (w : Solution) (r : C.Piece) :=
  pruneAll canTrim (job d C r) w

theorem from_list (h : Recorded d C) (hw : Written d C X w) (hk : Selected d C w r k)
    (e : X.Wire) (he : ((encoding h hw).idx e).val ∈ pickList d C w r k) :
    ((encoding h hw).idx e).val ∈ allDrops d C w r :=
  List.mem_flatMap.mpr ⟨_,hk,he⟩

theorem from_all (h : Recorded d C) (hw : Written d C X w) (hk : Selected d C w r k)
    (e : X.Wire) (he : X.a e ∈ fiber k ∨ X.b e ∈ fiber k)
    (hm : ((encoding h hw).idx e).val ∈ allDrops d C w r) :
    ((encoding h hw).idx e).val ∈ pickList d C w r k :=
  (prune_touch h hw hk _ he).mp hm

theorem selected_quote (h : Recorded d C) (hw : Written d C X w)
    (hk : Selected d C w r k) :
    NonsepAt h hw r k ∧ ScopePass d C w r k (pickList d C w r k) := by
  have ha := ((pruneNames_iff h hw).mp hk).2.2.1
  have hn : 3 ≤ (fiber k).card := ha.trans (card_le_card (filter_subset _ _))
  obtain ⟨_,hc,ht⟩ := (pruneOptions_iff h).mp (prune_has hk)
  exact ⟨sub_member h hw r k _ hc hn,(canTrim_iff h).mp ht⟩

theorem selected_certificate (ho : Downward X) (hk : Selected d C w r k)
    (ht : LocalTicket h hw P r k) :
    let D := pickList d C w r k
    Mandate.Certified G (fun e : Kept h hw D => X.a e.val) (fun e => X.b e.val)
      (fiber k) X.level (decide (k = r)) (limit r k) (Outer.Pruned.restrict (encoding h hw) D P) :=
  local_priced ho (selected_quote h hw hk).1 (selected_quote h hw hk).2 ht

theorem selected_inc (ho : Downward X) (hk : Selected d C w r k)
    (ht : LocalTicket h hw P r k) (hi : v ∈ fiber k) :
    P v ⊆ Labelled.inc X.a X.b v := by
  intro e he
  let D := pickList d C w r k
  let y : Kept h hw D := ⟨e,ht.1 v hi e he⟩
  have hy : y ∈ Outer.Pruned.restrict (encoding h hw) D P v :=
    mem_filter.mpr ⟨mem_univ _,he⟩
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp
    (((selected_certificate ho hk ht).1 v hi ⟨y,hy⟩).2.1 hy)).2⟩

theorem selected_only (ho : Downward X) (hk : Selected d C w r k)
    (ht : LocalTicket h hw P r k) (hi : v ∈ fiber k) :
    OnlyAt (Outer.Pruned.restrict (encoding h hw) (allDrops d C w r) P)
      (fun e => X.a e.val) (fun e => X.b e.val) v := by
  apply local_preserve (fun _ he => (prune_drop h hw he).1) (prune_bypass h hw canTrim r) hi
    (from_list h hw hk) (fun e he => from_all h hw hk e (.inl (mem_fiber.mpr he)))
  exact fun he => ((selected_certificate ho hk ht).1 v hi he).2

end Poly.Layout.Physical.Remote
