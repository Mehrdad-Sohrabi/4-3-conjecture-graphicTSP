import Poly.SuppressBound
import Poly.SuppressMean

/-! # The two automatic terminal programs

Only the physical edge array and terminal labels are input. In the
three-terminal case one fresh integer labels the temporary hub.
-/

namespace Poly.Suppress
open GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Coupling Coupling.Stack Coupling.Stack.Bits Coupling.Source Coupling.Physical

def duoInput (a : Duo) : Source.Input ℕ :=
  let s := reduce (a.1,[a.2.1,a.2.2])
  ((a.1,addEdge s.1 a.2.1 a.2.2),shifted s.2 1,0)

def trioInput (a : Trio) : Source.Input (ℕ × ℕ) :=
  let s := reduce (a.1,[a.2.1.2,a.2.2.1,a.2.2.2])
  ((a.1,Source.star s.1 a.2.1.1 a.2.1.2 a.2.2.1 a.2.2.2),shifted s.2 3,0,1)

def duo := computeTwo ∘ duoInput
def trio := computeThree ∘ trioInput

@[fun_prop] theorem route_time {A : Type} {c : A ↪ List Bool} {g : A → MGraph}
    {t : A → List ℕ} (hg : ComputableInPolyTime g c encMGraph)
    (ht : ComputableInPolyTime t c Cut.E) :
    ComputableInPolyTime (fun a => reduce (g a,t a)) c enc := reduce_time.comp (hg.prod ht)

theorem duo_time : ComputableInPolyTime duo encDuo encDummy := by
  apply computeTwo_time.comp
  unfold duoInput addEdge shifted
  polytime

theorem trio_time : ComputableInPolyTime trio encTrio (encHub encThree) := by
  apply computeThree_time.comp
  unfold trioInput Source.star shifted
  polytime

theorem duo_machine : RunsInPolyTime encDuo encDummy duo :=
  runsInPolyTime_of_computableInPolyTime duo_time

theorem trio_machine : RunsInPolyTime encTrio (encHub encThree) trio :=
  runsInPolyTime_of_computableInPolyTime trio_time

end Poly.Suppress
