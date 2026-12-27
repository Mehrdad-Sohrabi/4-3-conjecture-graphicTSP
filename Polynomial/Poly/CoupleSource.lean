import Poly.CoupleFinal
import Poly.CoupleSmall
import Poly.KernelSpec
import Poly.MatchFactors

/-!
# From primitive kernels to physical witnesses

A leaf is either the triple-edge piece or a primitive kernel and
distinguished edge index. Internal instructions carry three position
lists. All lists of outcomes are computed inside the machine, including
the perfect matchings, their binary masses and complements.
-/

namespace Poly.Coupling.Source
open Stack Stack.Bits Machine Physical
open GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Poly.Matching.Graph

abbrev Seed := Option Kernel.In
abbrev Command := Option Code × Seed
abbrev Program := List Command
abbrev Request (ι : Type) := (MGraph × Program) × List ℕ × ι
abbrev encSeed := encOption Kernel.encIn
abbrev encCommand := encPair (encOption U) encSeed
abbrev encProgram := encList encCommand
abbrev encRequest {ι : Type} (i : ι ↪ List Bool) :=
  encPair (encPair encMGraph encProgram) (encPair I i)

def factors : Kernel.In → Law Bits.Vector := complementLaw ∘ Kernel.distribution

def leaf (x : Seed) := x.elim triple factors

def command (x : Command) : Instr Code Bits.Vector :=
  (x.1, if x.1.isSome then empty else leaf x.2)

def render (p : Program) := p.map command
def run := Bits.evaluate ∘ render
def prepare {ι : Type} (r : Request ι) : Job ι := ((r.1.1,render r.1.2),r.2)
def dummy := solveTwo ∘ prepare
def hub := solveThree ∘ prepare

theorem factors_time : ComputableInPolyTime factors Kernel.encIn (encLaw E) :=
  complementLaw_time.comp Kernel.distribution_time

theorem leaf_time : ComputableInPolyTime leaf encSeed (encLaw E) :=
  optionElimWithInput (body:=fun _ => factors) id' (const triple) (factors_time.comp (snd _ _))

theorem command_time : ComputableInPolyTime command encCommand (encInstr U E) := by
  have h := fst (encOption U) encSeed
  exact h.prod (ComputableInPolyTime.ite (optionIsSome h) (const empty)
    (leaf_time.comp (snd _ _)))

theorem render_time : ComputableInPolyTime render encProgram (encTape U E) :=
  mapWithInput (f:=fun _ => command) id' (command_time.comp (snd _ _))

theorem run_time : ComputableInPolyTime run encProgram (encLaw E) :=
  evaluator_time.comp render_time

theorem run_machine : RunsInPolyTime encProgram (encLaw E) run :=
  runsInPolyTime_of_computableInPolyTime run_time

theorem prepare_time {ι : Type} (i : ι ↪ List Bool) :
    ComputableInPolyTime prepare (encRequest i) (encJob i) := by
  have h := fst (encPair encMGraph encProgram) (encPair I i)
  exact (((fst _ _).comp h).prod (render_time.comp ((snd _ _).comp h))).prod (snd _ _)

theorem dummy_time : ComputableInPolyTime dummy (encRequest encUnary) encDummy :=
  solveTwo_time.comp (prepare_time _)

theorem hub_time : ComputableInPolyTime hub (encRequest (encPair encUnary encUnary))
    (encHub encThree) :=
  solveThree_time.comp (prepare_time _)

theorem dummy_machine : RunsInPolyTime (encRequest encUnary) encDummy dummy :=
  runsInPolyTime_of_computableInPolyTime dummy_time

theorem hub_machine : RunsInPolyTime (encRequest (encPair encUnary encUnary))
    (encHub encThree) hub :=
  runsInPolyTime_of_computableInPolyTime hub_time

end Poly.Coupling.Source
