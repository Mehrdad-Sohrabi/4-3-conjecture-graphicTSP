import Poly.RedRunReady

/-! # An exit pair and a separate interior signal on protected triples -/
namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Gap.Missing Gap.Accounts Poly.Outer.Direct Poly.Layout Poly.Repair Dispatch Trim
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r : C.Piece}
    {k : C.Piece} {P : Fin n → Finset X.Wire}


def redDualNames (j : Job) (w : Solution) :=
  (terminals j w).filter fun i =>
    !(roundMembers j.1.2).contains i &&
    redCount (innerGates (j.1,w)) (row (fibers j.1.2) i) == 2

theorem redDualNames_iff (h : Recorded d C) (hw : Written d C X w) :
    name d C k ∈ redDualNames (job d C r) w ↔
      Leaves d C w r k ∧ ¬C.circlePart k ∧
        (activeVertices X k).card = 2 := by
  simp only [redDualNames,List.mem_filter,Bool.and_eq_true,Bool.not_eq_true',
    ← Bool.not_eq_true,List.contains_iff_mem,beq_iff_eq]
  change Leaves d C w r k ∧ (name d C k ∉ roundMembers d ∧
      redCount (innerGates ((graphInput G,d),w)) (row (fibers d) (name d C k)) = 2) ↔ _
  rw [round_at h,redCount_eq h hw]
  exact and_congr_right fun _ => and_congr (not_congr and_comm) Iff.rfl

theorem redDualNames_time :
    ComputableInPolyTime (fun a : Job × Solution => redDualNames a.1 a.2) EWJob EL := by
  have hj := fst EJob ESol
  have hw := snd EJob ESol
  have hd := hj.fst'.snd'
  have hi := innerGates_time.comp (hj.fst'.prod hw)
  exact select_triples hi hd terminals_time (roundMembers_time.comp hd)
where
  select_triples {α : Type} {e : α ↪ List Bool} {R : α → Rows}
      {D : α → Record} {U T : α → List ℕ}
      (hr : ComputableInPolyTime R e ER)
      (hd : ComputableInPolyTime D e ERecord)
      (hu : ComputableInPolyTime U e EL) (ht : ComputableInPolyTime T e EL) :
      ComputableInPolyTime (fun x => (U x).filter fun i =>
        !(T x).contains i &&
          redCount (R x) (row (fibers (D x)) i) == 2) e EL := by
    unfold EL at *
    unfold redCount
    fun_prop

def redDualScript (j : Job) (w : Solution) : Script :=
  let s := redScript j w
  let T := redMerge j.1.2 (gates (j.1,w)) (innerGates (j.1,w))
  ((s.1.1,distribute j.1.2 (redDualNames j w) T s.1.2),s.2)

theorem redDualScript_time :
    ComputableInPolyTime (fun a : Job × Solution => redDualScript a.1 a.2) EWJob encScript := by
  have hp := (fst EJob ESol).fst'
  have hg := gates_time.comp (hp.prod (snd EJob ESol))
  have hi := innerGates_time.comp (hp.prod (snd EJob ESol))
  have ht := redMerge_time hp.snd' hg hi
  exact (redScript_time.fst'.fst'.prod
    (distribute_time hp.snd' redDualNames_time ht redScript_time.fst'.snd')).prod
      redScript_time.snd'

def RingDual (X : Wiring C.packing G) (k : C.Piece) (P : Fin n → Finset X.Wire) :=
  (activeVertices X k = ∅ ∧ GateAt X P k) ∨
  ((activeVertices X k).card = 2 ∧ ∃ T, GateAt X T k ∧ ∀ i ∈ fiber k, P i = redReq (X:=X) T (X.requestAt k) i) ∨
  (activeVertices X k ≠ ∅ ∧ (activeVertices X k).card ≠ 2 ∧ ∀ i ∈ fiber k, P i = X.requestAt k i)

theorem redDual_reassigned (h : Recorded d C) (hw : Written d C X w)
    (hq : Outer.Requests (encoding h hw) (recipe (job d C r) w).1.2 P)
    (hb : Bundle P X.a X.b) :
    ∃ Q, Outer.Requests (encoding h hw) (redDualScript (job d C r) w).1.2 Q ∧ Bundle Q X.a X.b ∧
      (∀ k, (Leaves d C w r k ∨ name d C k ∈ arms (job d C r) w) →
        C.circlePart k → ∀ v ∈ fiber k, Q v = X.requestAt k v) ∧
      (∀ k, ¬(Leaves d C w r k ∨ name d C k ∈ arms (job d C r) w) → ∀ v ∈ fiber k, Q v = P v) ∧
      (∀ k, Leaves d C w r k → ¬C.circlePart k → RingDual X k Q) := by
  obtain ⟨R,hr,hb',hi,hd⟩ := red_reassigned h hw hq hb
  obtain ⟨T,ht,hb'',hs⟩ := gates_spec h hw
  obtain ⟨hu,hj⟩ := innerGates_spec h hw
  let U := redDualNames (job d C r) w
  have hx (k) : name d C k ∈ U ↔ Leaves d C w r k ∧ ¬ C.circlePart k ∧ (activeVertices X k).card = 2 :=
    redDualNames_iff h hw
  refine ⟨_,divide h hw (red_merge_req h hw ht hu) hr U,?_,?_,?_,?_⟩
  · intro v
    rw [splitReq]
    split
    · rw [redReq]
      split
      · exact hj v
      exact hb'' v
    exact hb' v
  · intro k hk hc v hv
    have hn : name d C k ∉ U := fun hh => ((hx k).mp hh).2.1 hc
    rw [split_at h hv,ite_eq_right hn]
    exact ((hi k hk).resolve_right (fun hh => hh.2.1 hc)).2 v hv
  · intro k hk v hv
    have hn : name d C k ∉ U := fun hh => hk (.inl ((hx k).mp hh).1)
    rw [split_at h hv,ite_eq_right hn,hd k hk v hv]
  intro k hk hc
  by_cases he : name d C k ∈ U
  · refine .inr (.inl ⟨((hx k).mp he).2.2,T,fun v _ => hs v,?_⟩)
    intro v hv
    rw [split_at h hv,ite_eq_left he,redReq,redReq,internals_eq X hv]
  rcases hi k (.inl hk) with ⟨hn,hi⟩|⟨_,_,hz,hg⟩
  · refine .inr (.inr ⟨hn.resolve_left hc,fun hh => he ((hx k).mpr ⟨hk,hc,hh⟩),?_⟩)
    intro v hv
    rw [split_at h hv,ite_eq_right he,hi v hv]
  refine .inl ⟨hz,?_⟩
  intro v hv
  rw [split_at h hv,ite_eq_right he]
  exact hg v hv

end Poly.Layout.Physical
