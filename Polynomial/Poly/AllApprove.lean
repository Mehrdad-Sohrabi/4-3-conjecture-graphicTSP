import Poly.PruneBridgeResult
import Poly.AllClean
import Poly.AllAssign
import Poly.TrimController
import Poly.ScopeKept

namespace Poly.Layout.Physical.Remote.All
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
structure Approved (h : Recorded d C) (hw : Written d C X w) (r : C.Piece)
    (P Q : Fin n → Finset X.Wire) (l : Coupling.Law (List Bool)) : Prop where
  spec : Outer.Pruned.Spec (encoding h hw) (allDrops d C w r) Q l
  avoids : ∀ v, ∀ e ∈ Q v, ((encoding h hw).idx e).val ∉ allDrops d C w r
  same : ∀ k, ¬ Selected d C w r k → name d C k ∉ targets (job d C r) w →
    ∀ i ∈ fiber k, Q i = P i
  pivot : ∀ k, name d C k ∈ targets (job d C r) w →
    ∃ i ∈ fiber k, Q i = X.outs k
  ticket : ∀ k, Selected d C w r k → LocalTicket h hw Q r k

theorem approve (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (ha : ∀ k, Selected d C w r k → ∃ P,
      Outer.Requests (encoding h hw) (All.tickets (job d C r) w (name d C k)) P ∧ Clean h hw P r k)
    (hsupp : ∀ k, Selected d C w r k →
      Supports X k (subGraph d C k (All.chosen (job d C r) w (name d C k)).1))
    (hq : Outer.Requests (encoding h hw) T P) (hp : Bundle P X.a X.b) :
    ∃ Q, Approved h hw r P Q (prunedLaw (job d C r) w (targets (job d C r) w)
      (allDrops d C w r) (All.merged (job d C r) w T)) := by
  have ho := down hm.1 hm.2.1
  obtain ⟨L,hL⟩ := orientation (S:=targets (job d C r) w) (r:=r) h hw ho
    (fun k hk => ((targets_iff h hw ho hm.1).mp hk).2.2)
  obtain ⟨Q,hQ,hs,ht⟩ := All.assigned h hw r ha hq
  have hu (k) (hk : name d C k ∉ targets (job d C r) w) : L k = none := by
    by_contra hn
    exact hk ((hL.marked k).mpr (Option.isSome_iff_ne_none.mpr hn))
  have hf (i) (hn : ¬Selected d C w r (C.owner i)) : OnlyAt Q X.a X.b i := by
    unfold OnlyAt
    rw [hs _ hn i (mem_fiber.mpr rfl)]
    exact hp i
  obtain ⟨hi,hx⟩ := All.clean_at hf (fun k hk => (ht k hk).2)
  have hd := All.drop_inside h hw r
  have hl (e) (he : ((encoding h hw).idx e).val ∈ allDrops d C w r) :
      L (C.owner (X.a e)) = none := hu _ (All.not_pivot h hw hm (All.prune_drop h hw he).2)
  have hb := All.detour h hw r hsupp
  have ha := All.clean_bundle L hb (fun k hk => hu k (All.not_pivot h hw hm hk)) hf
    (fun k hk => (ht k hk).2)
  have hz := pruned_ready ho hL hQ hi hl (pruned_active L hd hl hx) ha
    (detour_bridge L hm.2.2.2.1 hd hl hb)
  refine ⟨recovered L Q,hz,?_,?_,?_,?_⟩
  · intro i e he
    have hi : i ∈ fiber (C.owner i) := mem_fiber.mpr rfl
    cases hh : L (C.owner i) with
    | none =>
      rw [rec_same hh hi] at he
      exact hx _ _ he
    | some t =>
      rw [rec_changed hh hi] at he
      split at he
      · exact fun hd' => (mem_filter.mp he).2.2
          (mem_fiber.mpr ((hd _ hd').symm.trans (mem_fiber.mp (mem_filter.mp he).2.1)))
      exact (notMem_empty _ he).elim
  · exact fun k hk hn i hi => (rec_same (hu k hn) hi).trans (hs k hk i hi)
  · intro k hk
    obtain ⟨t,hl⟩ := Option.isSome_iff_exists.mp ((hL.marked k).mp hk)
    exact ⟨_,t.left,by rw [rec_changed hl t.left,ite_eq_left rfl]⟩
  exact fun k hk => All.ticket_localize (ht k hk).1 (fun i hi => rec_same (hu k (All.not_pivot h hw hm hk)) hi)

end Poly.Layout.Physical.Remote.All
