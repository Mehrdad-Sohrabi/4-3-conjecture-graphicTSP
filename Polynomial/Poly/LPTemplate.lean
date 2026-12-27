import Poly.LPController

/-! Generate a fixed schedule for a labelled block. The initial LP solution
determines the active support, the high vertices, and the constrained
triangles during execution of this schedule. -/
namespace Poly.Face.Controller
open Adaptive Cslib.Complexity Finset Gap
variable {V : Type} [DecidableEq V] (a : Index V)

def indexOf (i j : V) : ℕ := (a.cells.atIndex.symm (.inl (i,j))).val
def indices (i : V) : List ℕ := List.ofFn fun k => indexOf a i (a.atIndex k)

def guards : Label V → List Guard
  | .inl ((i,j),_) => [((true,false),[indexOf a i j])]
  | .inr (.inl (i,_)) => [((false,true),indices a i)]
  | .inr (.inr (i,j,k)) => [((false,false),indices a i),
      ((false,false),indices a j),((false,false),indices a k)]

def profile (r : Label V) (b : Bool) : Mask V :=
  ⟨fun _ _ => !b, fun _ => match r with
    | .inr (.inl _) => b
    | _ => !b⟩

def branch (r : Label V) (b : Bool) : LinearInequality :=
  let p := baseRow a.size (profile r b) r
  ⟨coeffs a.cols.atIndex p.1,p.2⟩

def template (r : Label V) : Template := (guards a r,branch a r true,branch a r false)
def templates := List.ofFn fun k => template a ((baseLabels a).atIndex k)

def schedule (G : SimpleGraph V) [DecidableRel G.Adj] (s : V) (D : List (V × V)) : Task :=
  (objectiveData a G s,a.cols.size,templates a,(stages D).map (batch a (limit a.size D)))

def decodeFirst (w : List ℚ) := readFlow (decodeQ a.cells.atIndex w)
def recoverPair (D : List (V × V)) (z : Result) :=
  (decodeFirst a z.1,recover D z.2)

variable [Fintype V]

omit [DecidableEq V] in
theorem total_eq (w : List ℚ) (i : V) :
    total w (indices a i) = ∑ j, decodeFirst a w i j := by
  rw [total,indices,List.map_ofFn,List.sum_ofFn,← Equiv.sum_comp a.atIndex]
  rfl

theorem template_eq (w : List ℚ) (r : Label V) :
    chooseRow w (template a r) =
      let p := baseRow a.size (classify (decodeFirst a w)) r
      LinearInequality.mk (coeffs a.cols.atIndex p.1) p.2 := by
  rcases r with (⟨⟨i,j⟩,k⟩|⟨i,k⟩|⟨i,j,k⟩)
  · have he : total w [indexOf a i j] = decodeFirst a w i j := by
      simp [total,decodeFirst,indexOf,readFlow,decodeQ]
    by_cases hz : decodeFirst a w i j = 0 <;> fin_cases k <;>
      simp [template,chooseRow,guards,allows,he,branch,baseRow,profile,classify,hz]
  · by_cases hh : 3 ≤ ∑ j, decodeFirst a w i j <;> fin_cases k <;>
      simp [template,chooseRow,guards,allows,total_eq,branch,baseRow,profile,classify,hh]
  · simp [template,chooseRow,guards,allows,total_eq,branch,baseRow,profile,classify]
    split_ifs <;> simp_all

variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem build_eq (s : V) (D : List (V × V)) (w : List ℚ) :
    build w (schedule a G s D) = encode a (classify (decodeFirst a w)) D := by
  simp only [build,schedule,encode,base,templates,render,List.map_ofFn,Function.comp_def,template_eq]

theorem schedule_eq (s : V) (D : List (V × V)) :
    recoverPair a D (run (schedule a G s D)) = onBlock a G s D := by
  simp only [run,recoverPair,onBlock,build_eq]
  rfl

theorem schedule_correct (hg : TwoConnected G) (hn : 4 ≤ Fintype.card V) (s : V)
    {D : List (V × V)} (hd : Enumerates G D) :
    let result := recoverPair a D (run (schedule a G s D))
    let x := realify result.1
    let z := realify result.2
    Feasible G x ∧ Capped x ∧ cost x = LP G ∧ HalfOptimal x z ∧
      penalty z ≤ 2 * (LP G - Fintype.card V) := by
  rw [schedule_eq]
  exact onBlock_correct a hg hn s hd

end Poly.Face.Controller
