import Poly.PackingMasks

/-! # A uniform decidable branch from binary graph input to a physical walk

Testing the length of the computed tour is equivalent to the criterion
on cycles and isolates. This uses only integer arithmetic and the
computed defect, without computing any quotient or testing the LP value.
-/

namespace Poly.PackingMasks
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Gap Poly.Trim Poly.Layout
open Poly.Block.Matrix Turing.MultiTapeTM ComputableInPolyTime

def accepts (p : Instance) :=
  decide (3 * (candidate p).sum + 4 ≤ 4 * order p.2 + 2 * p.2.2.1)

def walk (p : Instance) := (mgraphOfInput p.1).eulerWalk (candidate p)

def test (g : GraphInput) := accepts (g,coverData g)
def solve (g : GraphInput) := walk (g,coverData g)

theorem accepts_time : ComputableInPolyTime accepts encInstance encBool := by
  have h : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => decide (3 * p.1 + 4 ≤ 4 * p.2.1 + 2 * p.2.2))
      (encPair encUnary (encPair encUnary encUnary)) encBool := by polytime
  have hr := snd encGraphInput ERecord
  exact h.comp (g:=fun p : Instance => ((candidate p).sum,order p.2,p.2.2.1))
    ((Matching.sum' candidate_time).prod ((order_time.comp hr).prod hr.snd'.fst'))

theorem walk_time : ComputableInPolyTime walk encInstance encVertexList :=
  eulerWalk_polytime_binary.comp (g:=fun p : Instance => (mgraphOfInput p.1,candidate p))
    ((mgraphOfInput_polytime.comp (fst encGraphInput ERecord)).prod candidate_time)

theorem test_time : ComputableInPolyTime test encGraphInput encBool :=
  accepts_time.comp (id'.prod data_time)

theorem solve_time : ComputableInPolyTime solve encGraphInput encVertexList :=
  walk_time.comp (id'.prod data_time)

theorem test_machine : RunsInPolyTime encGraphInput encBool test :=
  runsInPolyTime_of_computableInPolyTime test_time

theorem solve_machine : RunsInPolyTime encGraphInput encVertexList solve :=
  runsInPolyTime_of_computableInPolyTime solve_time

variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}

theorem accepts_iff (hc : G.Connected) (hn : 2 ≤ n) (hd : Recorded d C) :
    accepts (graphInput G,d) = true ↔ Good C d := by
  rw [good_iff hc hn hd,accepts,decide_eq_true_eq,order_eq hd,hd.2.1]

theorem walk_eq (hc : G.Connected) (hn : 2 ≤ n) (hd : Recorded d C) :
    IsTourOutput G (walk (graphInput G,d)) ∧
      (walk (graphInput G,d)).length = (candidate (graphInput G,d)).sum := by
  have hw := wf_ofSimpleGraph G
  have hn' : 2 ≤ (ofSimpleGraph G).card := by rw [card_ofSimpleGraph]; exact hn
  have ht := tour hc hn hd
  simp only [walk,mgraphOfInput_graphInput,isTourOutput_iff_isTourWalk G]
  exact ⟨MGraph.isTourWalk_eulerWalk hw hn' ht,
    (MGraph.length_eulerWalk hw hn' ht).trans (size_eq _ _)⟩

theorem spec (hg : TwoConnected G) (hn : 4 ≤ n) :
    IsTourOutput G (solve (graphInput G)) ∧
    (test (graphInput G) = true →
      ((solve (graphInput G)).length : ℤ) ≤ ⌊4 * (LP G - 1) / 3⌋) := by
  obtain ⟨C,hd,hc⟩ := data_machine.2 hg hn
  have hcon := hg.connected (by simp;omega)
  obtain ⟨ht,he⟩ := walk_eq hcon (by omega) hd
  refine ⟨ht,fun hh => ?_⟩
  have hh' := (accepts_iff hcon (by omega) hd).mp hh
  have hj := (good_iff hcon (by omega) hd).mp hh'
  rw [solve,he,Int.le_floor]
  rw [Int.cast_natCast]
  have hj' : 3 * ((candidate (graphInput G,coverData (graphInput G))).sum : ℝ) + 4 ≤
      4 * (n : ℝ) + 2 * C.defect := by exact_mod_cast hj
  linarith

theorem rejected (hg : TwoConnected G) (hn : 4 ≤ n) (hh : test (graphInput G) = false) :
    let d := coverData (graphInput G)
    ∃ C : Cover G, Recorded d C ∧ (C.defect : ℝ) ≤ 2 * (LP G - n) ∧
      n + 2 + 2 * C.defect < 6 * cycles G d + 3 * isolated G d := by
  obtain ⟨C,hd,hc⟩ := data_machine.2 hg hn
  exact ⟨C,hd,hc,lt_of_not_ge fun h => Bool.false_ne_true
    (hh.symm.trans ((accepts_iff (hg.connected (by simp;omega)) (by omega) hd).mpr h))⟩

end Poly.PackingMasks
