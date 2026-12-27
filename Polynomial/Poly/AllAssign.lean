import Poly.AllTicket
import Poly.AllCompute

namespace Poly.Layout.Physical.Remote.All
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime Gap.Links Gap.Labelled Gap.Circle.Stem
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r k : C.Piece}
    {v : Fin n} {S : List ℕ} {T : Rows} {P Q : Fin n → Finset X.Wire}
    {L : ∀ k, Option (X.Pivot k)} {h : Recorded d C} {hw : Written d C X w}
    {l : Coupling.Law (List Bool)}
open Poly.Kernel Poly.Outer.Direct Poly.Weave Poly.Repair ArmPay

theorem ticket_localize (hp : LocalTicket h hw P r k) (he : ∀ i ∈ fiber k, Q i = P i) :
    LocalTicket h hw Q r k := by
  obtain ⟨R,hr,hp'⟩ := hp
  exact ⟨R,hr,fun i hi => (he i hi).trans (hp' i hi)⟩

theorem clean_localize (hp : Clean h hw P r k) (he : ∀ i ∈ fiber k, Q i = P i) :
    Clean h hw Q r k := by
  constructor
  · intro i hi
    rw [he i hi]
    exact hp.1 _ hi
  intro i hi
  unfold Outer.Pruned.restrict
  rw [he i hi]
  exact hp.2 _ hi

theorem assigned (h : Recorded d C) (hw : Written d C X w) (r : C.Piece)
    (ha : ∀ k, Selected d C w r k → ∃ P,
      Outer.Requests (encoding h hw) (All.tickets (job d C r) w (name d C k)) P ∧ Clean h hw P r k)
    (hq : Outer.Requests (encoding h hw) T P) :
    ∃ Q, Outer.Requests (encoding h hw) (All.merged (job d C r) w T) Q ∧
      (∀ k, ¬ Selected d C w r k → ∀ i ∈ fiber k, Q i = P i) ∧
      ∀ k, Selected d C w r k → LocalTicket h hw Q r k ∧ Clean h hw Q r k := by
  let j := job d C r
  have hget (k) : ∃ Q, Selected d C w r k →
      Outer.Requests (encoding h hw) (All.tickets j w (name d C k)) Q ∧ Clean h hw Q r k := by
    by_cases hk : Selected d C w r k
    · obtain ⟨Q,hQ⟩ := ha k hk
      exact ⟨Q,fun _ => hQ⟩
    exact ⟨P,fun he => (hk he).elim⟩
  choose F ht using hget
  let W := fun i => F (C.owner i) i
  refine ⟨splitReq d (pruneEligible j w) W P,⟨?_⟩,?_,?_⟩
  · intro i t
    change t ∈ row (distribute d (pruneEligible j w) (All.computed j w) T) i.val ↔ _
    simp only [distribute,order_eq h,row_range,splitReq,List.contains_iff_mem,←name_owner h]
    split
    · next hk =>
        change t ∈ row ((List.range (order d)).map _) i.val ↔ _
        rw [order_eq h,row_range,show j.1.2 = d from rfl,← name_owner h]
        exact (ht (C.owner i) hk).1.mem i t
    exact hq.mem i t
  · intro k hk i hi
    rw [split_at h hi,ite_eq_right hk]
  intro k hk
  have hs (i) (hi : i ∈ fiber k) : splitReq d (pruneEligible j w) W P i = F k i := by
    rw [split_at h hi,ite_eq_left hk]
    unfold W
    rw [show C.owner i = k from mem_fiber.mp hi]
  exact ⟨⟨F k,(ht k hk).1,hs⟩,clean_localize (ht k hk).2 hs⟩

end Poly.Layout.Physical.Remote.All
