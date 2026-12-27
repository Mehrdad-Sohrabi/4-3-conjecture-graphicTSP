import Poly.PruneLocalMachine
import Poly.RedRunDual

namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical
open Poly.Weave
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r k : C.Piece}
    {v : Fin n} {S : List ℕ} {T : Rows} {P : Fin n → Finset X.Wire}
    {L : ∀ k, Option (X.Pivot k)}
variable {h : Recorded d C} {hw : Written d C X w} {D : List ℕ}

def pruneEligible (j : Job) (w : Solution) :=
  (terminals j w).filter fun i =>
    !(roundMembers j.1.2).contains i &&
    decide (3 ≤ redCount (innerGates (j.1,w)) (row (fibers j.1.2) i))

theorem pruneEligible_iff (h : Recorded d C) (hw : Written d C X w) :
    name d C k ∈ pruneEligible (job d C r) w ↔
      Leaves d C w r k ∧ ¬C.circlePart k ∧
        3 ≤ (activeVertices X k).card := by
  simp only [pruneEligible,List.mem_filter,Bool.and_eq_true,Bool.not_eq_true',
    ← Bool.not_eq_true,List.contains_iff_mem,decide_eq_true_eq]
  change Leaves d C w r k ∧ (name d C k ∉ roundMembers d ∧
      3 ≤ redCount (innerGates ((graphInput G,d),w)) (row (fibers d) (name d C k))) ↔ _
  rw [round_at h,redCount_eq h hw]
  exact and_congr_right fun _ => and_congr (not_congr and_comm) Iff.rfl

theorem pruneEligible_time :
    ComputableInPolyTime (fun a : Job × Solution => pruneEligible a.1 a.2) EWJob EL := by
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
          decide (3 ≤ redCount (R x) (row (fibers (D x)) i))) e EL := by
    unfold EL at *
    unfold redCount
    fun_prop

abbrev TrimTest := Job → Solution → ℕ → List ℕ → Bool
abbrev TrimTime (f : TrimTest) :=
  ComputableInPolyTime (fun a : (Job × Solution) × ℕ × List ℕ => f a.1.1 a.1.2 a.2.1 a.2.2)
    (encPair EWJob (encPair encUnary EL)) encBool

def localDrop (j : Job) (w : Solution) (i : ℕ) (s : Trio) :=
  let K := graph j.1 w.1
  let H := room j.1 i
  (Outer.indices K).filter fun u =>
    H.edges.contains (K.endsN u) && !(cut3 H s).edges.contains (K.endsN u)

def pruneOptions (f : TrimTest) (j : Job) (w : Solution) (i : ℕ) :=
  let H := room j.1 i
  (skips3 H).filter fun s => pruneStrong (cut3 H s) && f j w i (localDrop j w i s)

def pruneNames (f : TrimTest) (j : Job) (w : Solution) :=
  (pruneEligible j w).filter fun i => !(pruneOptions f j w i).isEmpty

def pruneAll (f : TrimTest) (j : Job) (w : Solution) :=
  (pruneNames f j w).flatMap fun i =>
    localDrop j w i ((pruneOptions f j w i).headD (0,0,0))

def CanPrune (f : TrimTest) (d : Record) (C : Cover G) (w : Solution) (r k : C.Piece) :=
  let j := job d C r
  let i := name d C k
  let H := room j.1 i
  ∃ s ∈ skips3 H, Cut.Strong (cut3 H s) 2 ∧ f j w i (localDrop j w i s) = true

end Poly.Layout.Physical.Remote
