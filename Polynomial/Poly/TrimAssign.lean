import Poly.TrimChoose
import Poly.PruneLocalSpec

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

noncomputable def pickList (d : Record) (C : Cover G) (w : Solution) (r k : C.Piece) :=
  selection (job d C r) w (name d C k)

def LocalTicket (h : Recorded d C) (hw : Written d C X w) (P : Fin n → Finset X.Wire)
    (r k : C.Piece) :=
  let D := pickList d C w r k
  (∀ i ∈ fiber k, ∀ e ∈ P i, ((encoding h hw).idx e).val ∉ D) ∧
  Mandate.Emits (liveTape h hw D) (fiber k) (row (fibers d) (name d C k))
    (physicalRanks d w) (decide (k = r)) (Outer.Pruned.restrict (encoding h hw) D P)

theorem assigned (h : Recorded d C) (hw : Written d C X w) (r : C.Piece)
    (hq : Outer.Requests (encoding h hw) T P) :
    ∃ Q, Outer.Requests (encoding h hw) (merged (job d C r) w T) Q ∧
      (∀ k, name d C k ∉ pruneNames canTrim (job d C r) w → ∀ i ∈ fiber k, Q i = P i) ∧
      ∀ k, name d C k ∈ pruneNames canTrim (job d C r) w → LocalTicket h hw Q r k := by
  let j := job d C r
  choose F ht hp he using fun k => local_ticket_spec h hw r (pickList d C w r k)
  let W := fun i => F (C.owner i) i
  have hw' : Outer.Requests (encoding h hw) (computed j w) W := by
    constructor
    intro i t
    change t ∈ row (computed j w) i.val ↔ _
    change t ∈ row ((List.range (order d)).map _) i.val ↔ _
    rw [order_eq h,row_range,show j.1.2 = d from rfl,← name_owner h]
    exact (ht (C.owner i)).mem i t
  refine ⟨_,divide h hw hw' hq (pruneNames canTrim j w),?_,?_⟩
  · intro k hk i hi
    rw [split_at h hi,ite_eq_right hk]
  intro k hk
  have hs (i) (hi : i ∈ fiber k) : splitReq d (pruneNames canTrim j w) W P i = F k i := by
    rw [split_at h hi,ite_eq_left hk]
    unfold W
    rw [show C.owner i = k from mem_fiber.mp hi]
  constructor
  · intro i hi
    rw [hs i hi]
    exact hp k i
  intro i hi
  unfold Outer.Pruned.restrict
  rw [hs i hi]
  exact he k k i hi

def NonsepAt (h : Recorded d C) (hw : Written d C X w) (r k : C.Piece) :=
  Separation.Nonseparable (induced (fun e : Kept h hw (pickList d C w r k) => X.a e.val)
    (fun e => X.b e.val) (fiber k))

theorem local_priced (ho : Downward X) (hn : NonsepAt h hw r k)
    (hp : ScopePass d C w r k (pickList d C w r k)) (ht : LocalTicket h hw P r k) :
    let D := pickList d C w r k
    Mandate.Certified G (fun e : Kept h hw D => X.a e.val) (fun e => X.b e.val)
      (fiber k) X.level (decide (k = r)) (limit r k) (Outer.Pruned.restrict (encoding h hw) D P) :=
  (liveTape h hw _).from_total (liveFits h hw ho k _) (fun e => X.physical e.val)
    hn ht.2 hp.1 hp.2

end Poly.Layout.Physical.Remote
