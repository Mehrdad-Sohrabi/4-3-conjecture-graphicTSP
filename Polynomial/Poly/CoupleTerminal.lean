import Poly.CoupleGeometry
import Poly.CutResult

/-!
# Terminal results from an actual cubic kernel

The split tree, primitive matching distributions, synchronized couplings,
physical flags and minimum-cost witnesses are all computed inside the
machine. The geometric hypotheses only describe subdivision and removal
of the distinguished virtual edge or the distinguished hub.
-/

namespace Poly.Coupling.Source
open GraphicTSP Stack Stack.Bits Physical
variable {V : Type} [Fintype V] [DecidableEq V]
    {G J : MGraph} {s : ℕ} {X : Finset ℕ} {ix : List ℕ}

theorem from_block (hJ : Cut.Kernel J) (hb : Cut.Block J X) :
    ReadyTape (render (program J)) J.edges.length ∧
    (∀ z ∈ (Source.evaluate J).cells, Regular J z.value) ∧
    2 ≤ potential J.card (Source.evaluate J) (cycles J) := by
  have h := Cut.induction_spec hJ
  exact ⟨h.bill.sound.1,h.rows,Cut.strict_credit hJ hb⟩

theorem computeTwo_result {j : ℕ} {d : Fin s → ℕ} {T : Bool → ℕ → ℕ}
    (hG : G.WF) (hc : G.IsConnected) (hn : 1 ≤ G.card)
    (hJ : Cut.Kernel J) (hb : Cut.Block J X)
    (hi : ∀ k ∈ ix, k < J.edges.length) (hj : j < J.edges.length)
    (hd : ∀ i, d i < ix.length)
    (h : ∀ z : List Bool, z.length = J.edges.length → Regular J z → let x := pack bit ix j z;
      ∃ r : Realization V G x.2 s (live (subdivisionBits d) x), FrontTwo J z r x.1 (T x.1)) :
    ∃ a b, computeTwo ((G,J),ix,j) = some (a,b) ∧ a.1 = false ∧ b.1 = true ∧
      Accept G T a ∧ Accept G T b ∧ a.2.sum + 2*b.2.sum + 6 ≤ 4*G.card := by
  obtain ⟨hr,hr',hp⟩ := from_block hJ hb
  have hu : BitLaw (Source.evaluate J) J.edges.length := (certified hr).2.1
  have hh (z) (hz : z ∈ (Source.evaluate J).cells) :
      J.card = Fintype.card V ∧ recovered G d (pack bit ix j z.value) = cycles J z.value := by
    obtain ⟨r,he⟩ := h _ (hu.width _ hz) (hr' _ hz)
    obtain ⟨ho,hf⟩ := he.realize hJ.wf (hr' _ hz)
    exact ⟨ho,recover_two (x:=pack bit ix j z.value) r hf⟩
  simp only [computeTwo,dummy,Function.comp_apply,request,prepare]
  refine solveTwo_result (V:=V) (cycles:=recovered G d) hG hc hn hr hi hj hd ?_ ?_
  · intro z hz
    obtain ⟨r,he⟩ := h _ (hu.width _ hz) (hr' _ hz)
    exact ⟨r,by rw [(hh _ hz).2]; exact (he.realize hJ.wf (hr' _ hz)).2⟩
  obtain ⟨z,hz⟩ := first_row hu.valid
  have he : (Source.evaluate J).mean (fun x => (recovered G d (pack bit ix j x) : ℚ)) =
      (Source.evaluate J).mean (fun x => (cycles J x : ℚ)) :=
    Law.mean_congr _ (fun z hz => by rw [(hh _ hz).2])
  change 2 ≤ potential _ (Source.evaluate J) _
  rw [← (hh _ hz).1,potential]
  simp only [Function.comp_apply,he]
  exact hp

theorem computeThree_result {j : ℕ × ℕ} {k : ℕ} {d : Fin s → ℕ} {T : Fin 3 → ℕ → ℕ}
    (hG : G.WF) (hc : G.IsConnected) (hn : 1 ≤ G.card)
    (hJ : Cut.Kernel J) (hb : Cut.Block J X)
    (hi : ∀ k ∈ ix, k < J.edges.length) (hj : j.1 < J.edges.length ∧ j.2 < J.edges.length ∧ k < J.edges.length)
    (ho : ∀ z : List Bool, z.length = J.edges.length → Regular J z →
      Bits.read [j.1,j.2,k] z = pairBits (omission j z))
    (hd : ∀ i, d i < ix.length)
    (h : ∀ z : List Bool, z.length = J.edges.length → Regular J z → let x := pack omission ix j z;
      ∃ r : Realization V G x.2 s (live (subdivisionBits d) x), FrontThree J z r (T x.1)) :
    ∃ a b c, computeThree ((G,J),ix,j) = some (a,b,c) ∧ a.1 = 0 ∧ b.1 = 1 ∧ c.1 = 2 ∧
      Accept G T a ∧ Accept G T b ∧ Accept G T c ∧
      a.2.sum + b.2.sum + c.2.sum + 6 ≤ 4*G.card := by
  obtain ⟨hr,hr',hp⟩ := from_block hJ hb
  have hu : BitLaw (Source.evaluate J) J.edges.length := (certified hr).2.1
  have hh (z) (hz : z ∈ (Source.evaluate J).cells) :
      J.card = Fintype.card (Option V) ∧ recovered G d (pack omission ix j z.value) = cycles J z.value := by
    obtain ⟨r,he⟩ := h _ (hu.width _ hz) (hr' _ hz)
    obtain ⟨ho,hf⟩ := he.realize hJ.wf (hr' _ hz)
    exact ⟨ho,recover_three (x:=pack omission ix j z.value) r hf⟩
  have hv : Hub (Source.evaluate J) J.edges.length [j.1,j.2,k] (omission j) := by
    refine ⟨⟨![j.1,j.2,k],rfl,?_⟩,fun z hz => ho _ (hu.width _ hz) (hr' _ hz)⟩
    intro i
    fin_cases i
    · exact hj.1
    · exact hj.2.1
    exact hj.2.2
  simp only [computeThree,hub,Function.comp_apply,request,prepare]
  refine solveThree_result (V:=V) (cycles:=recovered G d) hG hc hn hr hi hv hd ?_ ?_
  · intro z hz
    obtain ⟨r,he⟩ := h _ (hu.width _ hz) (hr' _ hz)
    exact ⟨r,by rw [(hh _ hz).2]; exact (he.realize hJ.wf (hr' _ hz)).2⟩
  obtain ⟨z,hz⟩ := first_row hu.valid
  have he : (Source.evaluate J).mean (fun x => (recovered G d (pack omission ix j x) : ℚ)) =
      (Source.evaluate J).mean (fun x => (cycles J x : ℚ)) :=
    Law.mean_congr _ (fun z hz => by rw [(hh _ hz).2])
  change 2 ≤ potential _ (Source.evaluate J) _
  rw [← (hh _ hz).1,potential]
  simp only [Function.comp_apply,he]
  exact hp

end Poly.Coupling.Source
