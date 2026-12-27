import Poly.UnlockPatches

/-! # Polynomial selection across an entire list of exterior schedules -/
namespace Poly.Unlock.Patches
open GraphicTSP Poly.Trim Poly.Block Poly.Unlock.Seam
open Finset Gap Gap.Blocks Gap.Replacement
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {S T : Finset V}
    {n : ℕ} {f : Fin n ≃ V} {A : Rows} {u v : ↥S} {a b : ↥T}

open GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime

abbrev Input := Route × List Rows
abbrev EI := encPair ERoute (encList Trim.ER)

def batch (r : Input) := r.2.flatMap fun M => menu (r.1.1,M)
def offers (r : Input) := Bud.solve r.1 :: crossPairs (batch r)
def solve (r : Input) := Unlock.choose (r.1,offers r)

theorem batch_by_time {g : Trim.Pair → List Rows}
    (hg : ComputableInPolyTime g Trim.EP (encList Trim.ER)) :
    ComputableInPolyTime (fun r : Input => r.2.flatMap fun M => g (r.1.1,M))
      EI (encList Trim.ER) := by
  have hp := fst EI Trim.ER
  exact flatMapWithInput (f:=fun r : Input => fun M => g (r.1.1,M))
    (snd ERoute (encList Trim.ER)) (hg.comp (hp.fst'.fst'.prod (snd _ _)))

theorem batch_time : ComputableInPolyTime batch EI (encList Trim.ER) := batch_by_time menu_time

theorem offers_time : ComputableInPolyTime offers EI (encList Trim.EP) :=
  cons' (Bud.solve_time.comp (fst _ _)) (crossPairs_time.comp batch_time)

theorem solve_time : ComputableInPolyTime solve EI Trim.EP :=
  Unlock.choose_time.comp ((fst _ _).prod offers_time)

theorem solve_machine : RunsInPolyTime EI Trim.EP solve :=
  runsInPolyTime_of_computableInPolyTime solve_time

theorem accepts {p q : V} {L : List Rows} (hA : Codes A (G.comap f))
    (h : ∃ z ∈ offers ((A,coords f p,coords f q),L), Table f G p q z) :
    Table f G p q (solve ((A,coords f p,coords f q),L)) := by
  obtain ⟨z,hz,ht⟩ := h
  exact table_names f (choose_spec hA ⟨z,hz,table_good ht⟩)

end Poly.Unlock.Patches
