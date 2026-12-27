import Poly.SlimSolveGraph
import Poly.SupportDegree

/-! # Running the LP-support algorithm on the local labels of each block -/
namespace Poly.Slim
open GraphicTSP GraphicTSP.Input Poly.Block Gap.Slots
open Turing.MultiTapeTM ComputableInPolyTime

def large (p : Call) : List ℕ := globalWrite (p,matrix (relabel p))

theorem large_time : ComputableInPolyTime large encCall (encList encUnary) :=
  globalWrite_time.comp (g:=fun p => (p,matrix (relabel p)))
    (id'.prod (matrix_time.comp relabel_time))

def routine (k : ℕ) : Routine := fun p =>
  if p.2.2.2.length ≤ max 9 k then exactBlock (max 9 k) p else large p

theorem routine_time (k : ℕ) :
    ComputableInPolyTime (routine k) encCall (encList encUnary) := by
  have hl : ComputableInPolyTime (fun p : Call => p.2.2.2.length) encCall encUnary := by
    unfold encCall encEntry
    polytime
  exact ComputableInPolyTime.ite_decide
    (unary_le' hl (const _)) (exact_time _) large_time

def solve (k : ℕ) := Block.tour (routine k)

theorem solve_machine (k : ℕ) : RunsInPolyTime encGraphInput encVertexList (solve k) :=
  tour_machine (routine_time k)

variable {n : ℕ} {G : SimpleGraph (Fin n)} {b : Entry} {k : ℕ}

theorem local_good (L : Chart G b)
    (hs : ((ofSimpleGraph G).sub b.2.1 b.2.2).Nonsep)
    (hn : 4 ≤ b.2.1.length)
    (hd : LowDegree (Support.graph (relabel (ofSimpleGraph G,b))))
    {w : ℕ → ℝ} (hw : LocalLP (ofSimpleGraph G) b w) :
    Good (ofSimpleGraph G) b (large (ofSimpleGraph G,b)) w := by
  rw [L.relabel_eq] at hd
  obtain ⟨ht,hs'⟩ := matrix_spec (L.two hs hn) hn hd
  obtain ⟨hr,he⟩ := L.write_spec ht
  rw [large,L.relabel_eq]
  refine ⟨hr,?_⟩
  rw [InBudget,save,ite_eq_left hn,he]
  exact hs'.trans (mul_le_mul_of_nonneg_left (L.lp_bound hw) (by norm_num))

/-- The condition is local to the output of the block decomposition. It
    only concerns edges of the selected positive LP supports. -/
def Supported (G : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
  ∀ b ∈ blocks (ofSimpleGraph G,0), 4 ≤ b.2.1.length →
    b.2.2.length ≤ k ∨ LowDegree (Support.graph (relabel (ofSimpleGraph G,b)))

theorem solve_spec (hn : 4 ≤ n) (hc : G.Connected)
    (h : Supported G k ∨ 3*(n:ℝ) ≤ 2*Gap.LP G + 1) :
    IsTourOutput G (solve k (graphInput G)) ∧
    ((solve k (graphInput G)).length : ℤ) ≤ ⌊4 * (Gap.LP G - 1) / 3⌋ := by
  rcases h with h|h
  · apply batch_bound _ hn hc
    intro b hm w hw
    have hr : 0 ∈ (ofSimpleGraph G).verts := List.mem_range.mpr (by omega : 0 < n)
    have hs := isSimpleConn_ofSimpleGraph (by omega) hc
    have hb := isBlocksAlg_blocks.2 _ _ hs.1.1 hs.2.1 hr
    have L := chart hb hm
    by_cases he : b.2.2.length ≤ max 9 k
    · rw [routine,ite_eq_left he]
      exact bounded_entry blockBound hb hm he hw
    rw [routine,ite_eq_right he]
    have hl : 4 ≤ b.2.1.length := by
      by_contra! hlt
      exact he ((Block.small L hlt).trans (le_max_left _ _))
    have hd := (h b hm hl).resolve_left fun hk => he (hk.trans (le_max_right _ _))
    exact local_good L (hb.1 b hm).2.2.2.2.2 hl hd hw
  exact ⟨(finish_spec (by omega) hc _).1, high_lp hn hc h _⟩

/-- Lifting the labelled block vertices to their input names retains adjacency. -/
noncomputable def rename (L : Chart G b) (i : Fin b.2.1.length) : Fin n :=
  ⟨(L.namesAt i).val,List.mem_range.mp (L.vertices (L.labels_mem i))⟩

theorem rename_adj (L : Chart G b) {i j : Fin b.2.1.length} (h : L.labelled.Adj i j) :
    G.Adj (rename L i) (rename L j) := by
  obtain ⟨e,h⟩ := h
  have h₁ (u : Fin b.2.1.length) (hu : L.src e = L.namesAt u) :
      leftEnd G (L.edge e) = rename L u := by
    apply Fin.ext
    change ((ofSimpleGraph G).ends (L.edge e)).1 = (L.namesAt u).val
    rw [L.ends,hu]
  have h₂ (u : Fin b.2.1.length) (hu : L.dst e = L.namesAt u) :
      rightEnd G (L.edge e) = rename L u := by
    apply Fin.ext
    change ((ofSimpleGraph G).ends (L.edge e)).2 = (L.namesAt u).val
    rw [L.ends,hu]
  have he := (ordered G (L.edge e)).2
  rcases h with ⟨hi,hj⟩|⟨hj,hi⟩
  · rwa [h₁ i hi,h₂ j hj] at he
  rw [h₁ j hj,h₂ i hi] at he
  exact he.symm

theorem rename_bound (L : Chart G b) (i : Fin b.2.1.length) :
    (neigh L.labelled i).card ≤ (neigh G (rename L i)).card := by
  have hin : Function.Injective (rename L) :=
    fun _ _ h => L.labels_inj (congrArg Fin.val h)
  have he : (neigh L.labelled i).image (rename L) ⊆ neigh G (rename L i) := by
    intro j hj
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hj
    exact mem_neigh.mpr (rename_adj L (mem_neigh.mp hv))
  simpa only [Finset.card_image_of_injective _ hin] using Finset.card_le_card he

theorem supported_of_subcubic (hn : 4 ≤ n) (hc : G.Connected)
    (hd : ∀ x, (neigh G x).card ≤ 3) (k : ℕ) : Supported G k := by
  intro b hm _
  have hr : 0 ∈ (ofSimpleGraph G).verts := List.mem_range.mpr (by omega : 0 < n)
  have hs := isSimpleConn_ofSimpleGraph (by omega) hc
  have hb := isBlocksAlg_blocks.2 _ _ hs.1.1 hs.2.1 hr
  have L := chart hb hm
  right
  rw [L.relabel_eq]
  intro v hv
  exact Support.deg_le hv (fun i => (rename_bound L i).trans (hd _))

end Poly.Slim
