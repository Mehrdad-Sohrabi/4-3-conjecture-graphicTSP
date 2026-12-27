import Poly.CutResult
import Poly.Dispatch

/-! # A tour algorithm for cubic inputs

The whole graph can itself be used as the kernel. No deduction about
the conversion from an arbitrary cover to a kernel is needed here.
-/
namespace Poly.Cubic
open GraphicTSP GraphicTSP.MGraph GraphicTSP.PolyTime GraphicTSP.Input
open Turing.MultiTapeTM ComputableInPolyTime Coupling Coupling.Machine
open Coupling.Stack Coupling.Stack.Bits Coupling.Physical
variable {G : MGraph}

def choices (G : MGraph) : Menu :=
  (Source.evaluate G).cells.map (fun z => G.tourOfCover z.value)

def offer (g : GraphInput) := choices (mgraphOfInput g)
def solve := fromMenu offer

theorem choices_time : ComputableInPolyTime choices encMGraph encMenu := by
  exact mapWithInput (f:=fun G z => G.tourOfCover z.value) (cells_time Source.evaluate_time)
    (tourOfCover_polytime.comp ((fst _ _).prod (value_time (snd _ _))))

theorem offer_time : ComputableInPolyTime offer encGraphInput encMenu :=
  choices_time.comp mgraphOfInput_polytime

theorem machine : RunsInPolyTime encGraphInput encVertexList solve :=
  fromMenu_time offer_time

theorem size_factor (w : G.WF) {x : List Bool} (h : Cut.DegreeTwo G x) :
    G.size (G.ind (G.bits x)) = G.card := by
  have ht := sum_degOf w (G.ind (G.bits x))
  rw [Finset.sum_congr rfl (fun i hi => h i (List.mem_toFinset.mp hi)),
    Finset.sum_const,List.toFinset_card_of_nodup w.1,smul_eq_mul] at ht
  unfold MGraph.card
  omega

theorem admissible (h : Cut.Kernel G) (hc : G.IsConnected) (z)
    (hz : z ∈ (Source.evaluate G).cells) :
    G.IsTour (G.mult (G.tourOfCover z.value)) := by
  have hh := (Cut.induction_spec h).rows z hz
  exact isTour_tourOfCover_of_even h.wf hc (fun v hv => by rw [hh v hv]; decide)

theorem price (h : Cut.Kernel G) (hc : G.IsConnected) :
    let p := Source.evaluate G
    3 * p.mean (fun x => ((G.tourOfCover x).sum : ℚ)) +
      2 * (Cut.largeCount (Cut.tree G) : ℚ) + 2 ≤ 4 * G.card := by
  let p := Source.evaluate G
  let c := fun x => (Source.cycles G x : ℚ)
  have hu := Cut.induction_spec h
  have hv := hu.bill.sound
  have hp : Valid p := (certified hv.1).2.1.valid
  have hk : 2 * (Cut.largeCount (Cut.tree G) : ℚ) ≤ potential G.card p (Source.cycles G) :=
    hv.2
  have he : p.mean (fun x => ((G.tourOfCover x).sum : ℚ) + 2) =
      p.mean (fun x => (G.card : ℚ) + c x + c x) := by
    apply Law.mean_congr
    intro z hz
    have hh := cost_formula h.wf hc (by have := h.order; omega) (true,z.value)
    rw [size_factor h.wf (hu.rows z hz)] at hh
    change (G.tourOfCover z.value).sum + 2 = G.card + 2 * (Source.cycles G z.value) at hh
    unfold c
    exact_mod_cast (show (G.tourOfCover z.value).sum + 2 =
      G.card + Source.cycles G z.value + Source.cycles G z.value by omega)
  simp only [Law.mean_add,hp.mean_const] at he
  change 3 * p.mean (fun x => ((G.tourOfCover x).sum : ℚ)) + _ + _ ≤ _
  change _ ≤ (G.card : ℚ) + 4 - 6 * p.mean c at hk
  linarith

end Poly.Cubic
