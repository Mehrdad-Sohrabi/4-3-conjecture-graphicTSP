import Poly.LPRawSelection
import Poly.ReadMatrix

/-! Sparse version of the LP schedule. Test only the two orientations of
each input edge. This reduces the number of threshold tests to O(m+n)
even when the host is sparse. -/
namespace Poly.Face.Raw.Sparse
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Cslib.Complexity
open Controller Adaptive Gap Turing.MultiTapeTM ComputableInPolyTime

def dirs (H : MGraph) := H.edges ++ H.edges.map (fun p => (p.2,p.1))

def tests (n : ℕ) (D : List (ℕ × ℕ)) :=
  let b := D.length + 2*n
  trials b (fun k => row n (fun _ _ => 0) (fun _ => 1) k) ::
  trials b (fun k => row n (fun _ _ => 1) (fun _ => 0) k) ::
  (D.map (fun e => noUse n e.1 e.2) ++ D.map (fun e => takeEntry n e.1 e.2))

def scheduleOf (H : MGraph) : Task :=
  (initData H,H.card*H.card+H.card,table H.card,tests H.card (dirs H))

def translate (x : GraphInput) := scheduleOf (mgraphOfInput x)
def solve (x : GraphInput) := Controller.run (translate x)

abbrev encDirs := encList (encPair encUnary encUnary)

theorem dirs_time : ComputableInPolyTime dirs encMGraph encDirs := by
  unfold dirs encDirs
  polytime

set_option maxHeartbeats 700000 in
theorem tests_time :
    ComputableInPolyTime (fun x : ℕ × List (ℕ × ℕ) => tests x.1 x.2)
      (encPair encUnary encDirs) (encList EB) := by
  unfold tests EB ES ET noUse takeEntry trials empty encDirs
  polytime

theorem schedule_time : ComputableInPolyTime scheduleOf encMGraph EA := by
  have hn : ComputableInPolyTime MGraph.card encMGraph encUnary := by
    unfold MGraph.card; polytime
  have hp : ComputableInPolyTime (fun h : MGraph => h.card*h.card+h.card) encMGraph encUnary :=
    by polytime
  exact init_time.prod (hp.prod ((table_time.comp hn).prod (tests_time.comp (hn.prod dirs_time))))

theorem translate_time : ComputableInPolyTime translate encGraphInput EA :=
  schedule_time.comp mgraphOfInput_polytime

theorem solve_time : ComputableInPolyTime solve encGraphInput EZ :=
  Controller.run_time.comp translate_time

theorem machine : RunsInPolyTime encGraphInput EZ solve :=
  runsInPolyTime_of_computableInPolyTime solve_time

variable {n : ℕ}

def down (p : Fin n × Fin n) := (p.1.val,p.2.val)

theorem dirs_eq (G : SimpleGraph (Fin n)) :
    dirs (ofSimpleGraph G) = (order (Poly.labels G)).map down := by
  rw [dirs,order,List.map_append,List.map_ofFn,List.map_ofFn]
  have h : List.ofFn (ofSimpleGraph G).edges.get = (ofSimpleGraph G).edges :=
    List.ofFn_get _
  conv_lhs => rw [← h,List.map_ofFn]
  rfl

theorem tests_eq (D : List (Fin n × Fin n)) :
    tests n (D.map down) = (stages D).map (batch (v n) (limit (v n).size D)) := by
  simp only [tests,limit,idx_eq,List.length_map,stages,List.map_cons,List.map_append,
    List.map_map,Function.comp_def,down,penalty_eq,mass_eq]
  congr 3
  · exact congrArg (fun f => D.map f) (funext fun ⟨i,j⟩ => (noUse_eq i j _).symm)
  exact congrArg (fun f => D.map f) (funext fun ⟨i,j⟩ => (takeEntry_eq i j _).symm)

theorem translate_eq (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {s : Fin n} (hs : s.val = 0) :
    translate (graphInput G) = schedule (v n) G s (order (Poly.labels G)) := by
  rw [translate,mgraphOfInput_graphInput,scheduleOf,card_ofSimpleGraph,initial_eq G s hs,
    table_eq,dirs_eq,tests_eq]
  rfl

/-- One optimization and at most one feasibility test per candidate. -/
def queryBound (t : Task) : ℕ := 1 + (t.2.2.2.map fun g => g.2.length).sum

theorem queryBound_eq (g : GraphInput) :
    queryBound (translate g) = 14 * (edgesOfInput g).length + 4 * numVerts g + 3 := by
  simp [queryBound,translate,scheduleOf,tests,noUse,takeEntry,trials,each,
    List.map_map,Function.comp_def,List.map_const',dirs,mgraphOfInput,MGraph.card]
  omega

theorem solve_correct {G : SimpleGraph (Fin n)}
    (hg : TwoConnected G) (hn : 4 ≤ n) :
    let result := recoverPair (v n) (order (Poly.labels G)) (solve (graphInput G))
    let x := realify result.1
    let z := realify result.2
    Feasible G x ∧ Capped x ∧ cost x = LP G ∧ HalfOptimal x z ∧
        penalty z ≤ 2 * (LP G - n) := by
  classical
  let s : Fin n := ⟨0, by omega⟩
  rw [solve,translate_eq G (s:=s) rfl]
  simpa only [Fintype.card_fin] using
    schedule_correct (v n) hg (by simpa using hn) s (order_covers (Poly.labels G))

end Poly.Face.Raw.Sparse
