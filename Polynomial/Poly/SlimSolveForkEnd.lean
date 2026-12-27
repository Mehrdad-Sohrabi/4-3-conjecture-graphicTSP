import Poly.SlimSolveForkResult

/-! # End-to-end guarantees allowing a degree-four vertex -/
namespace Poly.Slim.Fork
open GraphicTSP GraphicTSP.MGraph GraphicTSP.Input Finset Poly.Block
open Gap.Slots

variable {n : ℕ} {G : SimpleGraph (Fin n)} {b : Entry}

theorem local_good (L : Chart G b) (hs : ((ofSimpleGraph G).sub b.2.1 b.2.2).Nonsep)
    (hn : 4 ≤ b.2.1.length) (he : Eligible L.labelled)
    {w : ℕ → ℝ} (hw : LocalLP (ofSimpleGraph G) b w) :
    Good (ofSimpleGraph G) b (localSolve (ofSimpleGraph G,b)) w := by
  obtain ⟨ht,hs'⟩ := rows_spec (L.two hs hn) hn he
  obtain ⟨hr,he'⟩ := L.write_spec ht
  rw [localSolve,L.relabel_eq]
  refine ⟨hr,?_⟩
  rw [InBudget,save,ite_eq_left hn,he']
  exact hs'.trans (mul_le_mul_of_nonneg_left (L.lp_bound hw) (by norm_num))

def Local (G : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
  ∀ b ∈ blocks (ofSimpleGraph G,0), ∀ L : Chart G b, 4 ≤ b.2.1.length →
    b.2.2.length ≤ k ∨ Eligible L.labelled

theorem mixed_solver (k : ℕ) :
    RunsInPolyTime encGraphInput encVertexList (tour (perBlock k)) ∧
    ∀ {n : ℕ} (G : SimpleGraph (Fin n)), 4 ≤ n → G.Connected →
      Local G k ∨ 3*(n:ℝ) ≤ 2*Gap.LP G + 1 →
      IsTourOutput G (tour (perBlock k) (graphInput G)) ∧
      ((tour (perBlock k) (graphInput G)).length : ℤ) ≤ ⌊4 * (Gap.LP G - 1) / 3⌋ := by
  refine ⟨tour_machine (block_time k),?_⟩
  intro n G hn hc h
  rcases h with h|h
  · apply batch_bound _ hn hc
    intro b hm w hw
    have hr : 0 ∈ (ofSimpleGraph G).verts := List.mem_range.mpr (by omega : 0 < n)
    have hs := isSimpleConn_ofSimpleGraph (by omega) hc
    have hb := isBlocksAlg_blocks.2 _ _ hs.1.1 hs.2.1 hr
    have L := chart hb hm
    by_cases he : b.2.2.length ≤ max 9 k
    · rw [perBlock,ite_eq_left he]
      exact bounded_entry blockBound hb hm he hw
    rw [perBlock,ite_eq_right he]
    have hl : 4 ≤ b.2.1.length := by
      by_contra! hlt
      exact he ((Block.small L hlt).trans (le_max_left _ _))
    have hd := (h b hm L hl).resolve_left fun hk => he (hk.trans (le_max_right _ _))
    exact local_good L (hb.1 b hm).2.2.2.2.2 hl hd hw
  exact ⟨(finish_spec (by omega) hc _).1,high_lp hn hc h _⟩

theorem deg_eq [DecidableRel G.Adj] (u : Fin n) :
    (ofSimpleGraph G).deg u.val = G.degree u := by
  let H := ofSimpleGraph G
  have he : neigh G u = G.neighborFinset u := by ext; simp
  have hl := Support.degree_sublist (H:=ofSimpleGraph G) (G:=G) (List.Sublist.refl _) u
  rw [he,G.card_neighborFinset_eq_degree] at hl
  refine le_antisymm hl ?_
  let A := univ.filter fun i : H.Edge => H.Incident i u.val
  have hsub : G.neighborFinset u ⊆ A.image ((labels G).other u) := by
    intro v hv
    have ha := G.mem_neighborFinset u v |>.mp hv
    obtain ⟨i,hi⟩ := (labels G).full u v ha
    have hh : (labels G).a i = u ∨ (labels G).b i = u ↔ H.Incident i u.val := by
      rw [Fin.ext_iff,Fin.ext_iff]
      rfl
    refine mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hh.mp (by tauto)⟩,?_⟩
    have := ha.ne
    unfold Edges.other
    grind
  exact (card_le_card hsub).trans card_image_le

theorem special_of_degree [DecidableRel G.Adj]
    (v : Fin n) (hv : G.degree v = 4) (hd : ∀ u, u ≠ v → G.degree u = 3) : Special G := by
  refine ⟨v,(deg_eq v).trans hv,?_⟩
  intro j hj hjv
  let i : Fin n := ⟨j,List.mem_range.mp hj⟩
  exact (deg_eq i).trans (hd i (fun h => hjv (congrArg Fin.val h)))

theorem direct_spec (h : Gap.TwoConnected G) (hn : 4 ≤ n) (he : Eligible G) :
    IsTourOutput G (fromMenu menu (graphInput G)) ∧
    ((fromMenu menu (graphInput G)).length : ℤ) ≤ ⌊4 * (Gap.LP G - 1) / 3⌋ := by
  obtain ⟨l,hl,ht,hp⟩ := offer_spec h hn he
  have hc := h.connected (by simp;omega)
  have hf := finish_spec (by omega : 2 ≤ n) hc (menu (graphInput G))
  have hu : ((fromMenu menu (graphInput G)).length : ℝ) ≤ l.sum :=
    Nat.cast_le.mpr (hf.2.2 _ hl ht)
  refine ⟨hf.1,?_⟩
  rw [Int.le_floor]
  push_cast
  linarith

/-- One degree-four vertex can be handled without any condition on
the computed support or on the feasible edge weights. -/
theorem single_exception :
    RunsInPolyTime encGraphInput encVertexList (fromMenu menu) ∧
    ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], 4 ≤ n → Gap.TwoConnected G →
      ∀ v, G.degree v = 4 → (∀ u, u ≠ v → G.degree u = 3) →
      IsTourOutput G (fromMenu menu (graphInput G)) ∧
      ((fromMenu menu (graphInput G)).length : ℤ) ≤ ⌊4 * (Gap.LP G - 1) / 3⌋ := by
  refine ⟨fromMenu_time menu_time,?_⟩
  intro n G _ hn h v hv hd
  exact direct_spec h hn (.inr (special_of_degree v hv hd))

end Poly.Slim.Fork
