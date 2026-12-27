import Poly.RedRunPaid

/-! # Requesting an exit pair on inactive noncircular terminals -/
namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Gap.Missing Gap.Accounts Poly.Outer.Direct Poly.Layout Poly.Repair Dispatch Trim
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r : C.Piece}
    {k : C.Piece} {P : Fin n → Finset X.Wire}


theorem covered_inner (h : Recorded d C) (hw : Written d C X w) :
    covered (innerGates ((graphInput G,d),w)) (row (fibers d) (name d C k)) ↔
      activeVertices X k ≠ ∅ := by
  obtain ⟨hp,_⟩ := innerGates_spec h hw
  obtain ⟨hv,he⟩ := cell h k
  have hm (i : Fin n) (hi : i ∈ fiber k) :
      (row (innerGates ((graphInput G,d),w)) i.val).isEmpty = false ↔
        X.Active k i := by
    have ht : (tape h hw).Lists (row (innerGates ((graphInput G,d),w)) i.val)
        (internalsAt X i) := hp.mem i
    have hx : row (innerGates ((graphInput G,d),w)) i.val ≠ [] ↔ (internalsAt X i).Nonempty :=
      (not_congr ((tape h hw).empty_iff ht)).trans ne_empty_iff_nonempty
    rw [List.isEmpty_eq_false_iff,hx,internals_eq X hi,Wiring.requestAt]
    by_cases ha : X.Active k i
    · rw [ite_eq_left ha]
      obtain ⟨e,_,_,_,hh,_⟩ := (show X.Active k i from ha)
      exact iff_of_true ⟨e,of_decide_eq_true hh⟩ ha
    simp [ha]
  simp only [covered,List.any_eq_true,Bool.not_eq_true',ne_empty_iff_nonempty]
  constructor
  · rintro ⟨j,hj,hg⟩
    let i : Fin n := ⟨j,hv.2 _ hj⟩
    have hi : i ∈ fiber k := he ▸ (mem_elems.mpr hj : i ∈ elems n _)
    exact ⟨i,mem_filter.mpr ⟨hi,(hm i hi).mp hg⟩⟩
  rintro ⟨i,hi⟩
  obtain ⟨hi,hg⟩ := mem_filter.mp hi
  exact ⟨i.val,mem_elems.mp (he.symm ▸ hi),(hm i hi).mpr hg⟩

def redNames (j : Job) (w : Solution) :=
  (terminals j w).filter fun i =>
    !(roundMembers j.1.2).contains i && !covered (innerGates (j.1,w)) (row (fibers j.1.2) i)

theorem redNames_time :
    ComputableInPolyTime (fun a : Job × Solution => redNames a.1 a.2) EWJob EL := by
  have hj := (fst EJob ESol).fst'
  have hi := innerGates_time.comp (hj.prod (snd EJob ESol))
  exact select_red hi hj.snd' terminals_time (roundMembers_time.comp hj.snd')
where
  select_red {α : Type} {e : α ↪ List Bool} {R : α → Rows}
      {D : α → Record} {U T : α → List ℕ}
      (hr : ComputableInPolyTime R e ER) (hd : ComputableInPolyTime D e ERecord)
      (hu : ComputableInPolyTime U e EL) (ht : ComputableInPolyTime T e EL) :
      ComputableInPolyTime (fun x => (U x).filter fun i =>
        !(T x).contains i && !covered (R x) (row (fibers (D x)) i)) e EL := by
    unfold EL at *
    fun_prop

theorem redNames_iff (h : Recorded d C) (hw : Written d C X w) :
    name d C k ∈ redNames (job d C r) w ↔
      Leaves d C w r k ∧ ¬ C.circlePart k ∧ activeVertices X k = ∅ := by
  simp only [redNames,List.mem_filter,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,
    List.contains_iff_mem]
  change Leaves d C w r k ∧ (name d C k ∉ roundMembers d) ∧
    ¬ covered (innerGates ((graphInput G,d),w)) (row (fibers d) (name d C k)) ↔ _
  rw [round_at h,covered_inner h hw,not_ne_iff]
  unfold Cover.circlePart RoundAt
  exact and_congr_right fun _ => and_congr (not_congr and_comm) Iff.rfl

end Poly.Layout.Physical
