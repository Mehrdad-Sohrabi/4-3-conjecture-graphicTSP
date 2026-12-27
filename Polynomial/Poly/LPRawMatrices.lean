import Poly.LPRawRead

/-! Dense rational matrices on the output tapes. The first matrix is
the capped optimum and the second is the selected half-integral point.
All order conversions and divisions by two are inside the machine. -/
namespace Poly.Face.Raw
open Controller GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Gap
open Turing.MultiTapeTM ComputableInPolyTime

abbrev Grid := List (List ℚ)
abbrev encGrid := encList (encList encRat)
abbrev encMatrices := encPair encGrid encGrid

def expose (n : ℕ) (r : Result) : Grid × Grid :=
  (each n (fun i => each n (fun j => r.1.getD (ident n i j) 0)),
   each n (fun i => each n (fun j => (r.2.getD (address n i j) 0 : ℚ) / 2)))

def matrices (g : GraphInput) := expose (numVerts g) (solve g)

theorem expose_time :
    ComputableInPolyTime (fun x : ℕ × Result => expose x.1 x.2) (encPair encUnary EZ) encMatrices := by
  unfold expose address ident encMatrices encGrid EZ EQ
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
  apply listGetDWithInput
  · fun_prop
  fun_prop

theorem matrices_time : ComputableInPolyTime matrices encGraphInput encMatrices :=
  expose_time.comp (numVerts_polytime.prod solve_time)

theorem matrices_machine : RunsInPolyTime encGraphInput encMatrices matrices :=
  runsInPolyTime_of_computableInPolyTime matrices_time

variable {n : ℕ}

def value (n : ℕ) (m : Grid) (i j : Fin n) : ℚ := (m.getD i.val []).getD j.val 0

theorem get_each {A : Type} (f : ℕ → A) (i : Fin n) (d : A) :
    (each n f).getD i.val d = f i.val := by
  unfold each
  rw [List.getD_eq_getElem _ _ (by simp),List.getElem_map,List.getElem_range]

theorem value_each (f : ℕ → ℕ → ℚ) (i j : Fin n) :
    value n (each n (fun i => each n (f i))) i j = f i.val j.val := by
  rw [value,get_each,get_each]

theorem expose_eq (n : ℕ) (r : Result) :
    (value n (expose n r).1, value n (expose n r).2) =
      recoverPair (v n) (allPairs n) r := by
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
  rw [matrices,numVerts_graphInput]
  exact h

theorem binary_selection :
    RunsInPolyTime encGraphInput encMatrices matrices ∧
    ∀ {n : ℕ} {G : SimpleGraph (Fin n)}, TwoConnected G → 4 ≤ n →
      let out := matrices (graphInput G)
      let x := realify (value n out.1)
      let z := realify (value n out.2)
      Feasible G x ∧ Capped x ∧ cost x = LP G ∧ HalfOptimal x z ∧
        penalty z ≤ 2 * (LP G - n) ∧
        ∃ C : Cover G, (C.defect : ℝ) ≤ penalty z := by
  refine ⟨matrices_machine,?_⟩
  intro n G hg hn
  obtain ⟨hx,hc,he,hz,hb⟩ := matrices_correct hg hn
  obtain ⟨P,hp⟩ := prepared_from_selection hx hz
  obtain ⟨C,hC⟩ := P.cover hx
  exact ⟨hx,hc,he,hz,hb,C,hC.trans_eq hp⟩

end Poly.Face.Raw
