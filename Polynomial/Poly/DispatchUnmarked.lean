import Poly.DispatchReceipt
import Poly.DispatchComplete
import Poly.PlainResult

/-! # Polynomial-time unmarked stages and the branch for marked stages -/
namespace Poly.Layout.Dispatch
open Trim Gap Gap.Contraction Gap.Links GraphicTSP GraphicTSP.PolyTime Finset Gap.Ear Gap.Ear.Wiring
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
    {o x : C.Piece} {s : List ℕ} {b : Bank} {f : Method}

def unmarked (u : InputS) : Answer := emit u.2.1.2 (Plain.perform u)

theorem unmarked_time : ComputableInPolyTime unmarked EIS EAns :=
  emit_time (snd EP ES).fst'.snd' Plain.perform_time

def combine (f : Method) (u : InputS) : Answer :=
  if (marks (stage u.1 u.2)).isEmpty then unmarked u else f u

theorem combine_time (hf : ComputableInPolyTime f EIS EAns) :
    ComputableInPolyTime (combine f) EIS EAns :=
  ComputableInPolyTime.ite ((listIsEmpty' _).comp (marks_time stage_time)) unmarked_time hf

def HandlesMarked (f : Method) (d : Record) (C : Cover G) (o : C.Piece) :=
  ∀ (s : List ℕ) (b : Bank) (x : C.Piece), Active d C o s →
    name d C x ∈ s → name d C x = s.headD (name d C o) →
    let p := task (job d C o) s
    let z := ask d b (parcel p)
    Ready z d C o x s (engine z p) →
    (marks (stage z p)).isEmpty = false →
    Outcome d C o s b (f (z,p))

theorem combined (h : Recorded d C) (hg : TwoConnected G) (hn : 3 ≤ Fintype.card (Fin n))
    (hf : HandlesMarked f d C o) : Handles (combine f) d C o := by
  intro s b x ha hx h₁ j p z hr
  change Outcome d C o s b (if (marks (stage z p)).isEmpty then unmarked (z,p) else f (z,p))
  split
  next hm =>
    have hfr : Framed z d C o x s (stage z p) := hr.prepared.spec
    have hw := Plain.perform_spec (hint:=z) h hg hn ha.1 hx ha.2.1
    rw [h₁] at hw
    exact ordinary_outcome (p:=p) h hg hn ha rfl hfr rfl hm hw
  next hm =>
    exact hf s b x ha hx h₁ hr (Bool.eq_false_iff.mpr hm)

end Poly.Layout.Dispatch
