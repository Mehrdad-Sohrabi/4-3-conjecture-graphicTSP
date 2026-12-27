import Poly.PruneLocalMachine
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


theorem pruneStrong_iff {H : MGraph} (hh : H.WF) :
    pruneStrong H = true ↔ Cut.Strong H 2 := by
  have hm : pruneStrong H = true ↔ ∀ i < H.edges.length + 1,
      H.ConnectedBy (H.edgeSet (Cut.after H [i])) := by
    simp only [pruneStrong,List.all_eq_true,List.mem_range,List.contains_iff_mem,MGraph.ConnectedBy]
    refine forall_congr' fun i => imp_congr_right fun hi => forall_congr' fun x =>
      imp_congr_right fun hx => forall_congr' fun y => imp_congr_right fun hy => ?_
    simp only [MGraph.mem_reachSel hh,List.mem_singleton,exists_eq_left,hx,true_and]
  rw [hm]
  constructor
  · intro h
    apply Cut.from_bridgeless
    refine ⟨MGraph.ConnectedBy.mono (fun _ _ => trivial) (h H.edges.length (by omega)),?_⟩
    intro f
    refine MGraph.ConnectedBy.mono ?_ (h f.val (Nat.lt_succ_of_lt f.isLt))
    intro e he heq
    subst e
    simp [Cut.after_spec] at he
  intro h i hi
  by_cases he : i < H.edges.length
  · let e : H.Edge := ⟨i,he⟩
    apply h.connected hh (B:={e}) (by simp)
    intro d hd
    simp [Cut.after_spec,← show e.val = i from rfl,Fin.val_inj]
    exact fun he => hd (mem_singleton.mpr he)
  apply h.connected hh (B:=∅) (by simp)
  intro e _
  rw [Cut.after_spec,List.mem_singleton]
  have := e.isLt
  omega

theorem prune_wf {H : MGraph} (hh : H.WF) (s : Trio) : (cut3 H s).WF :=
  ⟨hh.1,fun e he => hh.2 e (List.mem_filter.mp he).1⟩

end Poly.Layout.Physical.Remote
