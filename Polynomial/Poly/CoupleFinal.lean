import Poly.CouplePipelineSpec
import Poly.CoupleTracked

/-!
# Kernel list processing, from leaf laws to the two witness tables

`solveTwo_machine` and `solveThree_machine` apply to all requests.
For the guarantees below one certifies the leaf potentials, the cut
equations and the physical embedding of the surviving flags.
-/
namespace Poly.Coupling.Stack.Bits
open GraphicTSP Physical

variable {V : Type} [Fintype V] [DecidableEq V] {G : MGraph}
    {n s : ℕ} {ix : List ℕ} {t : Tape Code Vector} {credit : ℚ}

theorem solveTwo_charged {j : ℕ} {d : Fin s → ℕ}
    {cycles : Flags Bool → ℕ} {T : Bool → ℕ → ℕ}
    (hG : G.WF) (hc : G.IsConnected) (hn : 1 ≤ G.card)
    (ht : Charged t n (Fintype.card V) (cycles ∘ pack bit ix j) credit)
    (hk : 2 ≤ credit) (hi : ∀ k ∈ ix, k < n) (hj : j < n)
    (hd : ∀ i, d i < ix.length)
    (h : ∀ z ∈ (evaluate t).cells, let x := pack bit ix j z.value;
      ∃ r : Realization V G x.2 s (live (subdivisionBits d) x),
        r.dummyFactor x.1 (cycles x) (T x.1)) :
    ∃ a b, solveTwo ((G,t),ix,j) = some (a,b) ∧ a.1 = false ∧ b.1 = true ∧
      Accept G T a ∧ Accept G T b ∧ a.2.sum + 2*b.2.sum + 6 ≤ 4*G.card := by
  obtain ⟨hr,hc'⟩ := ht.sound
  exact solveTwo_result hG hc hn hr hi hj hd h (hk.trans hc')

theorem solveThree_charged {j : ℕ × ℕ} {k : ℕ} {d : Fin s → ℕ}
    {cycles : Flags (Fin 3) → ℕ} {T : Fin 3 → ℕ → ℕ}
    (hG : G.WF) (hc : G.IsConnected) (hn : 1 ≤ G.card)
    (ht : Charged t n (Fintype.card (Option V)) (cycles ∘ pack omission ix j) credit)
    (hk : 2 ≤ credit) (hi : ∀ i ∈ ix, i < n)
    (hj : Hub (evaluate t) n [j.1,j.2,k] (omission j))
    (hd : ∀ i, d i < ix.length)
    (h : ∀ z ∈ (evaluate t).cells, let x := pack omission ix j z.value;
      ∃ r : Realization V G x.2 s (live (subdivisionBits d) x),
        r.hubFactor (cycles x) (T x.1)) :
    ∃ a b c, solveThree ((G,t),ix,j) = some (a,b,c) ∧ a.1 = 0 ∧ b.1 = 1 ∧ c.1 = 2 ∧
      Accept G T a ∧ Accept G T b ∧ Accept G T c ∧
      a.2.sum + b.2.sum + c.2.sum + 6 ≤ 4*G.card := by
  obtain ⟨hr,hc'⟩ := ht.sound
  exact solveThree_result hG hc hn hr hi hj hd h (hk.trans hc')

end Poly.Coupling.Stack.Bits
