import Poly.SlimSolveNear

/-! # Pricing subgraphs close to the support -/
namespace Poly.Slim.Near
open GraphicTSP GraphicTSP.MGraph GraphicTSP.Input GraphicTSP.PolyTime
open Turing.MultiTapeTM ComputableInPolyTime

/-- Structural conditions on a spanning edge subset. The extra half
unit of LP value is needed only if rounding alone and the core estimate
both fail to pay the final two units in the scaled inequality. -/
def Suitable (H : MGraph) (L : ℝ) : Prop :=
  H.IsBridgeless ∧ LowDegree H ∧
    ((Suppress.core H []).IsSimple ∨ ¬ (∃ v ∈ H.verts, H.deg v = 3) ∨
      (∃ X, Cut.Block (Suppress.core H []) X) ∨ H.card % 3 = 1 ∨ (H.card : ℝ) + 1/2 ≤ L)

theorem good_offer {H : MGraph} {s : List ℕ} {L : ℝ}
    (hw : H.IsSimple) (hn : 4 ≤ H.card) (hl : (H.card : ℝ) ≤ L)
    (hs : s.Sublist (List.range H.edges.length)) (hj : Suitable (H.sub H.verts s) L) :
    H.IsTour (H.mult (offer (H,s))) ∧ 3 * ((offer (H,s)).sum : ℝ) + 4 ≤ 4 * L := by
  let J := H.sub H.verts s
  obtain ⟨hb,hd,hg⟩ := hj
  obtain ⟨ht,h₁,h₂⟩ := Suppress.estimate (Block.Family.sub_simple hw hs).1 hb hd hn
  obtain ⟨hv,hm⟩ := Block.Family.write_ok hs ht
  refine ⟨hv,?_⟩
  have hh : ((offer (H,s)).sum : ℝ) ≤ (Suppress.best J).sum := Nat.cast_le.mpr hm
  have hmin : (J.card : ℝ) ≤ L := hl
  have hi : 3 * ((Suppress.best J).sum : ℝ) + 4 ≤ 4 * L := by
    by_cases he : (J.card : ℝ) + 1/2 ≤ L
    · have hx : 3 * ((Suppress.best J).sum : ℝ) + 2 ≤ 4 * (J.card : ℝ) := by exact_mod_cast h₁
      linarith
    have hb' : 3 * (Suppress.best J).sum + 4 ≤ 4 * J.card := by
      rcases hg with h|h|⟨X,h⟩|h|h
      · exact h₂ (.inl h)
      · exact h₂ (.inr h)
      · by_cases hx : ∃ v ∈ J.verts, J.deg v = 3
        · have hw' := (Block.Family.sub_simple hw hs).1
          have hk := Suppress.cubic_core hw' hb hd hx
          have hs' := Suppress.above_mean hw' hb.1 hk
          have hp := Cut.strict_credit hk h
          exact_mod_cast (show 3 * ((Suppress.best J).sum : ℚ) + 4 ≤ 4 * J.card by
            change 3 * ((Suppress.best J).sum : ℚ) + 2 + _ ≤ 4 * J.card at hs'
            linarith)
        exact h₂ (.inr hx)
      · change J.card % 3 = 1 at h
        change 3 * (Suppress.best J).sum + 2 ≤ 4 * J.card at h₁
        omega
      exact (he h).elim
    have hx : 3 * ((Suppress.best J).sum : ℝ) + 4 ≤ 4 * (J.card : ℝ) := by exact_mod_cast hb'
    linarith
  linarith

def Found (k : ℕ) (H : MGraph) (r : List ℕ) (L : ℝ) :=
  ∃ s : List ℕ, s.Sublist (List.range H.edges.length) ∧
    Close k H r s ∧ Suitable (H.sub H.verts s) L

def select (k : ℕ) (g : GraphInput) := pick (mgraphOfInput g) (menu k g)

theorem select_time (k : ℕ) :
    ComputableInPolyTime (select k) encGraphInput (encList encUnary) :=
  pick_time.comp (g:=fun g => (mgraphOfInput g,menu k g))
    (mgraphOfInput_polytime.prod (menu_time k))

variable {n k : ℕ} {G : SimpleGraph (Fin n)}

theorem select_min (hn : 4 ≤ n) (hc : G.Connected)
    {l : List ℕ} (hm : l ∈ menu k (graphInput G))
    (ht : (ofSimpleGraph G).IsTour ((ofSimpleGraph G).mult l)) :
    (ofSimpleGraph G).IsTour ((ofSimpleGraph G).mult (select k (graphInput G))) ∧
    ((select k (graphInput G)).sum : ℝ) ≤ l.sum := by
  have hs := isSimpleConn_ofSimpleGraph (by omega) hc
  have hp := pick_spec hs.1.1 hs.2.1 (menu k (graphInput G))
  rw [select,mgraphOfInput_graphInput]
  exact ⟨hp.1,Nat.cast_le.mpr (hp.2 _ (List.mem_cons_of_mem _
    (List.mem_filter.mpr ⟨hm,(isTourB_iff hs.1.1 _).mpr ht⟩)))⟩

theorem select_near (hn : 4 ≤ n) (hc : G.Connected)
    (hf : Found k (ofSimpleGraph G) (Support.indices (graphInput G)) (Gap.LP G)) :
    (ofSimpleGraph G).IsTour ((ofSimpleGraph G).mult (select k (graphInput G))) ∧
    3 * ((select k (graphInput G)).sum : ℝ) + 4 ≤ 4 * Gap.LP G := by
  obtain ⟨s,hs,hd,hj⟩ := hf
  have hw := (isSimpleConn_ofSimpleGraph (by omega) hc).1
  have hm : offer (ofSimpleGraph G,s) ∈ menu k (graphInput G) := by
    rw [← mgraphOfInput_graphInput]
    exact listed_mem (by rwa [mgraphOfInput_graphInput]) (by rwa [mgraphOfInput_graphInput])
  have hh : 2 ≤ Fintype.card (Fin n) := by simp; omega
  have hmin := Gap.card_le_LP hh ((Gap.feasible_iff_connected hh).mpr hc)
  rw [Fintype.card_fin] at hmin
  obtain ⟨ht,hp⟩ := good_offer hw (by rwa [card_ofSimpleGraph]) (by rwa [card_ofSimpleGraph]) hs hj
  obtain ⟨hv,he⟩ := select_min hn hc hm ht
  exact ⟨hv,by linarith⟩

end Poly.Slim.Near
