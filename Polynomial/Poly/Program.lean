import Poly.Result

/-! # Polynomial evaluation of local Boolean rules in dependency order

Auxiliary bits are the first registers. Each instruction appends the
NAND of two earlier registers. Every output register is picked by its
own index. Out-of-range indices denote false, so there is a time bound
even on invalid programs. All indices in this intermediate format use
unary encoding. The binary representation of the host is unchanged.
-/
namespace Poly.Program
open GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime

abbrev Gate := ℕ × ℕ
abbrev EGate := encPair encUnary encUnary
abbrev EB := encList encBool
abbrev Code := List Gate × List ℕ
abbrev ECode := encPair (encList EGate) (encList encUnary)

def step (_ : Bool) (s : List Bool) (g : Gate) :=
  s ++ [!(s.getD g.1 false && s.getD g.2 false)]

def wire (p : List Bool × List Gate) := p.2.foldl (step false) p.1
def applyCode (p : List Bool × Code) :=
  let w := wire (p.1,p.2.1)
  p.2.2.map fun i => w.getD i false

theorem step_time :
    ComputableInPolyTime (fun p : (Bool × List Bool) × Gate => step p.1.1 p.1.2 p.2)
      (encPair (encPair encBool EB) EGate) EB := by
  unfold step EB EGate
  polytime

theorem wire_time : ComputableInPolyTime wire (encPair EB (encList EGate)) EB := by
  refine foldl_bounded (step:=step) (const false) (snd EB (encList EGate))
    (fst EB (encList EGate)) step_time (fun x l s => s.length = x.1.length + l.length)
    (fun _ => rfl) ?_ 6 1 ?_
  · intro x l s v _ h
    simp [step,h,Nat.add_assoc]
  intro x l s hl h
  have h₁ := (length_le_length_encList encBool x.1).trans
    (length_le_encPair_left EB (encList EGate) x)
  have h₂ := hl.length_le.trans ((length_le_length_encList EGate x.2).trans
    (length_le_encPair_right EB (encList EGate) x))
  have hs := length_encList_bool_le s le_rfl
  change ((encList encBool) s).length ≤ _
  simp only [pow_one]
  omega

theorem code_time : ComputableInPolyTime applyCode (encPair EB ECode) EB := by
  have h := wire_time.comp ((fst EB ECode).prod (snd EB ECode).fst')
  exact mapWithInput (snd EB ECode).snd' (listGetDWithInput (h.comp (fst _ _)) (snd _ _) false)

theorem machine : RunsInPolyTime (encPair EB ECode) EB applyCode :=
  runsInPolyTime_of_computableInPolyTime code_time

theorem wire_append (x : List Bool) (a b : List Gate) :
    wire (x,a++b) = wire (wire (x,a),b) := by simp [wire,List.foldl_append]

theorem gate (x : List Bool) (a : List Gate) (i j : ℕ) :
    let y := wire (x,a)
    wire (x,a++[(i,j)]) = y ++ [!(y.getD i false && y.getD j false)] := by
  rw [wire_append]
  rfl

theorem size (x : List Bool) (a : List Gate) : (wire (x,a)).length = x.length + a.length := by
  induction a generalizing x with
  | nil => rfl
  | cons g a ih =>
    change (wire (step false x g,a)).length = _
    rw [ih]
    simp [step]
    omega

end Poly.Program
