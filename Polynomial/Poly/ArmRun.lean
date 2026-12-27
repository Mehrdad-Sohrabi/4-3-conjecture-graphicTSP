import Poly.SortedChange

/-! # Switching single-exit cycle members to the internal request table -/
namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Gap.Missing Gap.Accounts Poly.Outer.Direct Poly.Layout Poly.Repair Dispatch Trim
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r : C.Piece}
    {k : C.Piece} {P : Fin n → Finset X.Wire}


def arms (j : Job) (w : Solution) :=
  (roundMembers j.1.2).filter fun i =>
    howMany (dropTable j w) (row (fibers j.1.2) i) == 1

theorem arms_iff (h : Recorded d C) (hw : Written d C X w) (ho : X.Down k) :
    name d C k ∈ arms (job d C r) w ↔ C.circlePart k ∧ (X.outs k).card = 1 := by
  rw [arms,List.mem_filter,show (job d C r).1.2 = d from rfl,round_at h,beq_iff_eq,
    count_out h hw ho]
  exact and_congr and_comm Iff.rfl

theorem arms_time :
    ComputableInPolyTime (fun a : Job × Solution => arms a.1 a.2) EWJob EL := by
  have hj := fst EJob ESol
  have hw := snd EJob ESol
  have hd := hj.fst'.snd'
  have hr := roundMembers_time.comp hd
  have hm := graph_time.comp (hj.fst'.prod hw.fst')
  have hy := ramps_time hm (ranks_time hd hw)
  exact arm_filter hy hd hr
where
  arm_filter {α : Type} {e : α ↪ List Bool} {R : α → Rows}
      {D : α → Record} {U : α → List ℕ}
      (hr : ComputableInPolyTime R e ER) (hd : ComputableInPolyTime D e ERecord)
      (hu : ComputableInPolyTime U e EL) :
      ComputableInPolyTime (fun x => (U x).filter fun i =>
        howMany (R x) (row (fibers (D x)) i) == 1) e EL := by
    unfold EL at *
    fun_prop

def armScript (j : Job) (w : Solution) : Script :=
  let s := recipe j w
  ((s.1.1,distribute j.1.2 (terminals j w ++ arms j w)
      (innerGates (j.1,w)) s.1.2),switches j w ++ arms j w)

theorem armScript_time :
    ComputableInPolyTime (fun a : Job × Solution => armScript a.1 a.2) EWJob encScript := by
  have hp := (fst EJob ESol).fst'
  have hg := innerGates_time.comp (hp.prod (snd EJob ESol))
  exact (recipe_time.fst'.fst'.prod
    (distribute_time hp.snd' (listAppend' terminals_time arms_time) hg recipe_time.fst'.snd')).prod
      (listAppend' switches_time arms_time)

theorem arm_reassigned (h : Recorded d C) (hw : Written d C X w)
    (hq : Outer.Requests (encoding h hw) (recipe (job d C r) w).1.2 P)
    (hb : Bundle P X.a X.b) :
    ∃ Q, Outer.Requests (encoding h hw) (armScript (job d C r) w).1.2 Q ∧ Bundle Q X.a X.b ∧
      (∀ k, (Leaves d C w r k ∨ name d C k ∈ arms (job d C r) w) → ∀ v ∈ fiber k, Q v = X.requestAt k v) ∧
      (∀ k, ¬(Leaves d C w r k ∨ name d C k ∈ arms (job d C r) w) → ∀ v ∈ fiber k, Q v = P v) := by
  obtain ⟨hi,hj⟩ := innerGates_spec h hw
  refine ⟨_,divide h hw hi hq (terminals (job d C r) w ++ arms (job d C r) w),?_,?_,?_⟩
  · intro v
    rw [splitReq]
    split
    · exact hj v
    exact hb v
  · intro k hk v hv
    rw [split_at h hv,ite_eq_left (List.mem_append.mpr hk),internals_eq X hv]
  intro k hk v hv
  rw [split_at h hv,ite_eq_right (fun hh => hk (List.mem_append.mp hh))]

end Poly.Layout.Physical
