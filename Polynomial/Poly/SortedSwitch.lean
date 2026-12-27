import Poly.SortedPorts
import Poly.SortedBatch

/-! # Mixing circuit switches with least-cost orders -/
namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Gap.Missing Gap.Accounts Poly.Outer.Direct Poly.Layout Poly.Repair Dispatch Trim
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical

def roundMembers (d : Record) :=
  (pieces d).filter fun k =>
    let s := row (fibers d) k
    decide (4 ≤ s.length) && (s.all fun i =>
      (neighbors (List.range (order d)) (interior d) i).length == 2)

def distribute (d : Record) (U : List ℕ) (A B : Rows) :=
  (List.range (order d)).map fun v =>
    if U.contains (leader d v) then row A v else row B v

def mixedScript (j : Job) (w : Solution) : Script :=
  let d := j.1.2
  let U := roundMembers d
  ((graph j.1 w.1,distribute d U (gates (j.1,w)) (tickets j.1 w j.2)),U)

def mixedScripts (p : Input) :=
  (pieces p.2).map fun r => mixedScript (p,r) (layout (p,r))

def blended := Outer.Direct.choices (plans mixedScripts)

theorem roundMembers_time : ComputableInPolyTime roundMembers ERecord EL := by
  unfold roundMembers
  polytime

theorem distribute_time {α : Type} {e : α ↪ List Bool} {d : α → Record} {U : α → List ℕ}
    {A B : α → Rows} (hd : ComputableInPolyTime d e ERecord)
    (hu : ComputableInPolyTime U e EL) (ha : ComputableInPolyTime A e ER)
    (hb : ComputableInPolyTime B e ER) :
    ComputableInPolyTime (fun a => distribute (d a) (U a) (A a) (B a)) e ER := by
  unfold distribute ER
  fun_prop

theorem mixedScript_time :
    ComputableInPolyTime (fun a : Job × Solution => mixedScript a.1 a.2)
      (encPair EJob ESol) encScript := by
  have hp := (fst EJob ESol).fst'
  have hw := snd EJob ESol
  have hu := roundMembers_time.comp hp.snd'
  have hg := gates_time.comp (hp.prod hw)
  have ht := plainScript_time.fst'.snd'
  exact (plainScript_time.fst'.fst'.prod (distribute_time hp.snd' hu hg ht)).prod hu

theorem blended_time : ComputableInPolyTime blended EI encMasks := by
  apply choices_time
  apply plans_time
  exact mapWithInput (f:=fun p r => mixedScript (p,r) (layout (p,r)))
    (pieces_time (snd _ _)) (mixedScript_time.comp (id'.prod layout_time))

variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r : C.Piece}

def RoundAt (C : Cover G) (k : C.Piece) :=
  4 ≤ (fiber k).card ∧ ∀ i ∈ fiber k, (Slots.neigh (Contraction.core C.packing) i).card = 2

theorem round_at (h : Recorded d C) (k : C.Piece) :
    name d C k ∈ roundMembers d ↔ RoundAt C k := by
  obtain ⟨hv,he⟩ := cell h k
  have hi (i : Fin n) : i.val ∈ row (fibers d) (name d C k) ↔ i ∈ fiber k := by
    rw [← mem_elems,he]
  simp only [roundMembers,List.mem_filter,name_mem h k,true_and,Bool.and_eq_true,
    decide_eq_true_eq,all_valid hv,hi,order_eq h,neighbors_card,(interior_codes h).eq,
    beq_iff_eq,← hv.card,he,RoundAt]

end Poly.Layout.Physical
