import Poly.RedRunScript

/-! # Counting active vertices in the computed interior table -/
namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Gap.Missing Gap.Accounts Poly.Outer.Direct Poly.Layout Poly.Repair Dispatch Trim
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r : C.Piece}
    {k : C.Piece} {P : Fin n → Finset X.Wire}


def redCount (A : Rows) (s : List ℕ) :=
  (s.map fun i => if (row A i).isEmpty then 0 else 1).sum

theorem redCount_eq (h : Recorded d C) (hw : Written d C X w) :
    redCount (innerGates ((graphInput G,d),w)) (row (fibers d) (name d C k)) =
      (activeVertices X k).card := by
  obtain ⟨hp,_⟩ := innerGates_spec h hw
  obtain ⟨hv,he⟩ := cell h k
  let s := row (fibers d) (name d C k)
  have hx : (fiber k).image Fin.val = s.toFinset := by
    ext x
    rw [← he]
    simp only [mem_image,mem_elems,List.mem_toFinset]
    exact ⟨fun ⟨i,hi,e⟩ => e ▸ hi,fun hc => ⟨⟨x,hv.2 x hc⟩,hc,rfl⟩⟩
  rw [redCount,← List.sum_toFinset _ hv.1,hx.symm,sum_image Fin.val_injective.injOn,
    activeVertices,card_filter]
  apply sum_congr rfl
  intro i hi
  have ht : (tape h hw).Lists (row (innerGates ((graphInput G,d),w)) i.val)
      (internalsAt X i) := hp.mem i
  simp only [List.isEmpty_iff,(tape h hw).empty_iff ht,internals_eq X hi,Wiring.requestAt]
  by_cases ha : X.Active k i
  · obtain ⟨e,_,_,_,hh,_⟩ := (show X.Active k i from ha)
    have hn : X.insideAt k i ≠ ∅ := ne_empty_iff_nonempty.mpr ⟨e,of_decide_eq_true hh⟩
    simp [ha,hn]
  simp [ha]

def redTripleNames (j : Job) (w : Solution) :=
  (terminals j w).filter fun i =>
    !(roundMembers j.1.2).contains i &&
    howMany (dropTable j w) (row (fibers j.1.2) i) == 3 &&
    redCount (innerGates (j.1,w)) (row (fibers j.1.2) i) == 2

theorem redTripleNames_iff (h : Recorded d C) (hw : Written d C X w) (hd : X.Down k) :
    name d C k ∈ redTripleNames (job d C r) w ↔
      Leaves d C w r k ∧ ¬C.circlePart k ∧ (X.outs k).card = 3 ∧
        (activeVertices X k).card = 2 := by
  simp only [redTripleNames,List.mem_filter,Bool.and_eq_true,Bool.not_eq_true',
    ← Bool.not_eq_true,List.contains_iff_mem,beq_iff_eq]
  change Leaves d C w r k ∧ ((name d C k ∉ roundMembers d ∧
      howMany (dropTable (job d C r) w) (row (fibers d) (name d C k)) = 3) ∧
      redCount (innerGates ((graphInput G,d),w)) (row (fibers d) (name d C k)) = 2) ↔ _
  rw [round_at h,count_out h hw hd,redCount_eq h hw,and_assoc]
  exact and_congr_right fun _ => and_congr (not_congr and_comm) Iff.rfl

theorem redTripleNames_time :
    ComputableInPolyTime (fun a : Job × Solution => redTripleNames a.1 a.2) EWJob EL := by
  have hj := fst EJob ESol
  have hw := snd EJob ESol
  have hd := hj.fst'.snd'
  have hi := innerGates_time.comp (hj.fst'.prod hw)
  have hm := graph_time.comp (hj.fst'.prod hw.fst')
  have hy := ramps_time hm (ranks_time hd hw)
  exact select_triples hi hy hd terminals_time (roundMembers_time.comp hd)
where
  select_triples {α : Type} {e : α ↪ List Bool} {R B : α → Rows}
      {D : α → Record} {U T : α → List ℕ}
      (hr : ComputableInPolyTime R e ER) (hb : ComputableInPolyTime B e ER)
      (hd : ComputableInPolyTime D e ERecord)
      (hu : ComputableInPolyTime U e EL) (ht : ComputableInPolyTime T e EL) :
      ComputableInPolyTime (fun x => (U x).filter fun i =>
        !(T x).contains i && howMany (B x) (row (fibers (D x)) i) == 3 &&
          redCount (R x) (row (fibers (D x)) i) == 2) e EL := by
    unfold EL at *
    unfold redCount
    fun_prop

end Poly.Layout.Physical
