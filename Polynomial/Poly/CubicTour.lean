import Poly.Cubic

/-! # From the mean number of components to one deterministic tour -/
namespace Poly.Cubic
open GraphicTSP GraphicTSP.MGraph GraphicTSP.PolyTime GraphicTSP.Input
open Turing.MultiTapeTM ComputableInPolyTime Coupling
open Coupling.Stack Coupling.Stack.Bits Coupling.Physical
variable {G : MGraph} {n : ℕ} {F : SimpleGraph (Fin n)}

def best (G : MGraph) := pick G (choices G)
theorem best_time : ComputableInPolyTime best encMGraph (encList encUnary) :=
  pick_time.comp (g := fun H => (H,choices H)) (id'.prod choices_time)

theorem estimate (h : Cut.Kernel G) (hc : G.IsConnected)
    (hp : 2 ≤ potential G.card (Source.evaluate G) (Source.cycles G)) :
    G.IsTour (G.mult (best G)) ∧ 3 * (best G).sum + 4 ≤ 4 * G.card := by
  let p := Source.evaluate G
  let c := fun x => (Source.cycles G x : ℚ)
  have hu := Cut.induction_spec h
  have hv : Valid p := (certified hu.bill.sound.1).2.1.valid
  have hm := pick_spec h.wf hc (choices G)
  refine ⟨hm.1,?_⟩
  have he : p.mean (fun x => ((best G).sum : ℚ) + 2) ≤
      p.mean (fun x => (G.card : ℚ) + c x + c x) := by
    apply Law.mean_mono
    intro z hz
    have hh := cost_formula h.wf hc (by have := h.order;omega) (true,z.value)
    rw [size_factor h.wf (hu.rows z hz)] at hh
    change (G.tourOfCover z.value).sum + 2 = G.card + 2 * (Source.cycles G z.value) at hh
    have ha : (best G).sum ≤ (G.tourOfCover z.value).sum := by
      apply hm.2
      apply List.mem_cons_of_mem
      apply List.mem_filter.mpr
      exact ⟨List.mem_map.mpr ⟨z,hz,rfl⟩,(isTourB_iff h.wf _).mpr (admissible h hc z hz)⟩
    unfold c
    exact_mod_cast (show (best G).sum + 2 ≤
      G.card + Source.cycles G z.value + Source.cycles G z.value by omega)
  simp only [Law.mean_add,hv.mean_const] at he
  change 2 ≤ (G.card : ℚ) + 4 - 6 * p.mean c at hp
  exact_mod_cast (show 3 * ((best G).sum : ℚ) + 4 ≤ 4 * (G.card : ℚ) by linarith)

theorem guaranteed (hn : 4 ≤ n) (hc : F.Connected)
    (h : Cut.Kernel (ofSimpleGraph F))
    (hp : 2 ≤ potential (ofSimpleGraph F).card (Source.evaluate (ofSimpleGraph F))
      (Source.cycles (ofSimpleGraph F))) :
    IsTourOutput F (solve (graphInput F)) ∧
    3 * (solve (graphInput F)).length + 4 ≤ 4 * n ∧
    ((solve (graphInput F)).length : ℤ) ≤ ⌊4 * (Gap.LP F - 1) / 3⌋ := by
  let H := ofSimpleGraph F
  have hl := isSimpleConn_ofSimpleGraph (by omega) hc
  have he := estimate h hl.2.1 hp
  have hvalid := (finish_spec (by omega) hc (offer (graphInput F))).1
  have hsize : (solve (graphInput F)).length ≤ (best H).sum := by
    have hx : solve (graphInput F) = H.eulerWalk (best H) := by
      simp only [solve,fromMenu,finish,offer,mgraphOfInput_graphInput,best,H]
    rw [hx,MGraph.length_eulerWalk h.wf hl.2.2 he.1]
    exact MGraph.size_mult_le _
  have hlen : 3 * (solve (graphInput F)).length + 4 ≤ 4 * n := by
    have hu := he.2
    rw [card_ofSimpleGraph] at hu
    exact le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 3 hsize) 4) hu
  refine ⟨hvalid,hlen,?_⟩
  have hh : 2 ≤ Fintype.card (Fin n) := by simp;omega
  have hp' := Gap.card_le_LP hh ((Gap.feasible_iff_connected hh).mpr hc)
  rw [Fintype.card_fin] at hp'
  rw [Int.le_floor]
  push_cast
  have hr : 3 * ((solve (graphInput F)).length : ℝ) + 4 ≤ 4 * n := by exact_mod_cast hlen
  linarith

end Poly.Cubic
