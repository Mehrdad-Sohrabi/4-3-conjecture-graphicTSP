import Poly.LPSparseRead
import Poly.LPRawMatrices

/-! Dense rational matrices on the output tapes. The first matrix is
the capped optimum and the second is the selected half-integral point.
All order conversions and divisions by two are inside the machine. -/
namespace Poly.Face.Raw.Sparse
open Controller GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Gap
open Turing.MultiTapeTM ComputableInPolyTime

def expose (n : ℕ) (d : List (ℕ × ℕ)) (r : Result) : Grid × Grid :=
  (each n (fun i => each n (fun j => r.1.getD (ident n i j) 0)),
   each n (fun i => each n (fun j => (findEntry d.reverse r.2 i j : ℚ) / 2)))

def matrices (g : GraphInput) := expose (numVerts g) (dirs (mgraphOfInput g)) (solve g)

theorem expose_time :
    ComputableInPolyTime (fun x : ℕ × List (ℕ × ℕ) × Result => expose x.1 x.2.1 x.2.2)
      (encPair encUnary (encPair encDirs EZ)) encMatrices := by
  unfold expose ident encMatrices encGrid EZ EQ
  apply ComputableInPolyTime.prod
  · apply each_time
    · fun_prop
    apply each_time
    · fun_prop
    apply listGetDWithInput
    · fun_prop
    fun_prop
  apply each_time
  · fun_prop
  apply each_time
  · fun_prop
  apply rat_div' _ (const 2)
  apply (rat_natCast.comp unary_to_binary).comp
  exact find_time.comp (g := fun x : ((ℕ × List (ℕ × ℕ) × Result) × ℕ) × ℕ => ((x.1.1.2.1.reverse,x.1.1.2.2.2),(x.1.2,x.2))) (by
    unfold encDirs
    polytime)

theorem matrices_time : ComputableInPolyTime matrices encGraphInput encMatrices :=
  expose_time.comp (numVerts_polytime.prod ((dirs_time.comp mgraphOfInput_polytime).prod solve_time))

theorem matrices_machine : RunsInPolyTime encGraphInput encMatrices matrices :=
  runsInPolyTime_of_computableInPolyTime matrices_time

variable {n : ℕ}

theorem expose_eq (D : List (Fin n × Fin n)) (r : Result) :
    (value n (expose n (D.map down) r).1, value n (expose n (D.map down) r).2) =
      recoverPair (v n) D r := by
  apply Prod.ext
  · funext i j
    simp only [expose,value_each,recoverPair]
    rfl
  · funext i j
    simp only [expose,value_each,recoverPair,recover_eq]

theorem matrices_correct {G : SimpleGraph (Fin n)}
    (hg : TwoConnected G) (hn : 4 ≤ n) :
    let out := matrices (graphInput G)
    let x := realify (value n out.1)
    let z := realify (value n out.2)
    Feasible G x ∧ Capped x ∧ cost x = LP G ∧ HalfOptimal x z ∧
      penalty z ≤ 2 * (LP G - n) := by
  have h := solve_correct hg hn
  rw [← expose_eq] at h
  rw [matrices,numVerts_graphInput,mgraphOfInput_graphInput,dirs_eq]
  exact h

theorem binary_selection :
    RunsInPolyTime encGraphInput encMatrices matrices ∧
    (∀ g, queryBound (translate g) = 14 * (edgesOfInput g).length + 4 * numVerts g + 3) ∧
    ∀ {n : ℕ} {G : SimpleGraph (Fin n)}, TwoConnected G → 4 ≤ n →
      let out := matrices (graphInput G)
      let x := realify (value n out.1)
      let z := realify (value n out.2)
      Feasible G x ∧ Capped x ∧ cost x = LP G ∧ HalfOptimal x z ∧
        penalty z ≤ 2 * (LP G - n) ∧
        ∃ C : Cover G, (C.defect : ℝ) ≤ penalty z := by
  refine ⟨matrices_machine,queryBound_eq,?_⟩
  intro n G hg hn
  obtain ⟨hx,hc,he,hz,hb⟩ := matrices_correct hg hn
  obtain ⟨P,hp⟩ := prepared_from_selection hx hz
  obtain ⟨C,hC⟩ := P.cover hx
  exact ⟨hx,hc,he,hz,hb,C,hC.trans_eq hp⟩

end Poly.Face.Raw.Sparse
