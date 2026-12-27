import Poly.CoupleBitMachine
import Poly.CoupleDerived

/-!
# One machine from factor lists at the leaves to local witnesses

The survivor list records, for each internal physical edge, the index
of the corresponding kernel edge. Repeated indices extend a selection
along all edges of a subdivided path. Additional indices specify the
boundary. For a hub the first two bits determine the omitted spoke.
-/

namespace Poly.Coupling.Stack.Bits
open GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Machine Physical

abbrev Job (ι : Type) := (MGraph × Tape Code Vector) × List ℕ × ι
abbrev encJob {ι : Type} (d : ι ↪ List Bool) :=
  encPair (encPair encMGraph (encTape U E)) (encPair I d)
abbrev encThree : Fin 3 ↪ List Bool :=
  ⟨fun i => encUnary i.val, fun _ _ h => Fin.ext (encUnary.injective h)⟩

def omission (k : ℕ × ℕ) (x : Vector) : Fin 3 :=
  if bit k.1 x then (if bit k.2 x then 2 else 1) else 0

def pack {ι σ : Type} (state : ι → Vector → σ) (ix : List ℕ) (i : ι) (x : Vector) :=
  (state i x,read ix x)

def issue {ι σ : Type} (state : ι → Vector → σ) (r : Job ι) :=
  (r.1.1,(evaluate r.1.2).map (pack state r.2.1 r.2.2))

def solveTwo := (fun x : MGraph × Law (Flags Bool) => dummyResult x.1 x.2) ∘ issue bit
def solveThree := (fun x : MGraph × Law (Flags (Fin 3)) => hubResult x.1 x.2) ∘ issue omission

theorem bit_time : ComputableInPolyTime (fun x : ℕ × Vector => bit x.1 x.2)
    (encPair encUnary E) encBool := getDB' (snd _ _) (fst _ _)

theorem omission_time : ComputableInPolyTime
    (fun x : (ℕ × ℕ) × Vector => omission x.1 x.2) (encPair (encPair encUnary encUnary) E)
    encThree := by
  have a := fst (encPair encUnary encUnary) E
  have x := snd (encPair encUnary encUnary) E
  have f := bit_time.comp (((fst _ _).comp a).prod x)
  have g := bit_time.comp (((snd _ _).comp a).prod x)
  exact ComputableInPolyTime.ite f
    (ComputableInPolyTime.ite g (const 2) (const 1)) (const 0)

theorem issue_time {ι σ : Type} {d : ι ↪ List Bool} {e : σ ↪ List Bool}
    {state : ι → Vector → σ}
    (hs : ComputableInPolyTime (fun x : ι × Vector => state x.1 x.2) (encPair d E) e) :
    ComputableInPolyTime (issue state) (encJob d) (encIssue e) := by
  have h := fst (encPair encMGraph (encTape U E)) (encPair I d)
  have he := evaluator_time.comp ((snd _ _).comp h)
  have hr := (snd (encPair encMGraph (encTape U E)) (encPair I d)).comp (fst (encJob d) E)
  have hi := snd (encJob d) E
  have ha := hs.comp (((snd _ _).comp hr).prod hi)
  have hb := read_time.comp (((fst _ _).comp hr).prod hi)
  exact ((fst _ _).comp h).prod
    (map_time (f:=fun r : Job ι => pack state r.2.1 r.2.2) he (ha.prod hb))

theorem solveTwo_time : ComputableInPolyTime solveTwo (encJob encUnary) encDummy :=
  dummy_result_time.comp (issue_time (state:=bit) bit_time)

theorem solveThree_time : ComputableInPolyTime solveThree (encJob (encPair encUnary encUnary))
    (encHub encThree) :=
  (hub_result_time encThree).comp (issue_time (state:=omission) omission_time)

theorem solveTwo_machine : RunsInPolyTime (encJob encUnary) encDummy solveTwo :=
  runsInPolyTime_of_computableInPolyTime solveTwo_time

theorem solveThree_machine : RunsInPolyTime (encJob (encPair encUnary encUnary))
    (encHub encThree) solveThree :=
  runsInPolyTime_of_computableInPolyTime solveThree_time

end Poly.Coupling.Stack.Bits
