import Gap.AdaptiveDarts
import Poly.CutBipartite

/-! # Suppressing a trimmed graph and pulling back small cuts

Every protected triple in the physical graph gives a block of the kernel
closed by the dummy edge. In its absence each nonterminal belongs to a
two-edge shore avoiding the terminals. A colouring of this same kernel
gives the directed signs on all physical edges, without assuming any tour
bound fails.
-/

namespace Poly.Red
open Gap Gap.Adaptive
open Finset GraphicTSP Obstruction Peripheral Flexible Policy Labelled Terminal Source Source.Chains Slots Shore
open scoped Classical

variable {J : MGraph} {e : J.Edge}

theorem delta_eq_boundary (J : MGraph) (S : Finset ℕ) :
    Cut.delta J S = Obstruction.boundary J S := by
  ext f
  simp only [Cut.boundary,Obstruction.boundary,mem_filter,mem_univ,true_and,
    Matching.Crosses,mem_toList]
  tauto

theorem kernel_of_valid (h : Policy.Valid e) : Cut.Kernel J := by
  refine ⟨h.wf,h.cubic,?_,?_⟩
  · intro S hs
    rw [delta_eq_boundary]
    exact h.two hs
  have hs : ({(J.ends e).1,(J.ends e).2} : Finset ℕ) ⊆ J.verts.toFinset :=
    insert_subset (List.mem_toFinset.mpr (h.wf.fst_mem e))
      (singleton_subset_iff.mpr (List.mem_toFinset.mpr (h.wf.snd_mem e)))
  have hl := card_le_card hs
  rw [card_pair (h.wf.fst_ne_snd e),List.toFinset_card_of_nodup h.wf.nodup] at hl
  exact hl

theorem block_iff_robust (J : MGraph) (A : Finset ℕ) :
    Cut.Block J A ↔ Policy.Robust J A := by
  constructor
  · intro h
    refine ⟨h.sub,h.large,?_⟩
    intro S
    rw [← delta_eq_boundary]
    exact h.bound S
  · rintro ⟨hsub,hsize,h⟩
    refine ⟨hsize,hsub,?_⟩
    intro S
    rw [delta_eq_boundary]
    exact h S

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {G H : SimpleGraph V}
  {p a x y b : V}

theorem valid_trim (t : Trim G H p a x y) (hne : p ≠ a)
    (P : Chains H (Core H p a) E) : Policy.Valid P.edge :=
  Protected.valid P (Protected.regular P hne t.red.2.2.1 t.red.2.2.2) t.red.2.1

theorem kernel_trim (t : Trim G H p a x y) (hne : p ≠ a)
    (P : Chains H (Core H p a) E) : Cut.Kernel P.closed.graph :=
  kernel_of_valid (valid_trim t hne P)

theorem darts_of_coloured (P : Chains H (Core H p a) E) (c : ℕ → Bool)
    (hc : Policy.Coloured P.closed.graph c) : ∃ f, Darts H p a f := by
  obtain ⟨f,hf,hp,ha⟩ := Darts.normalize P c hc
  exact Darts.lift P f hf hp ha

theorem block_of_protected (t : Trim G H p a x y) (hd : Subcubic G)
    (P : Chains H (Core H p a) E) {A : Finset V}
    (hs : 3 ≤ A.card) (h : Protected H p a A) :
    ∃ X, Cut.Block P.closed.graph X := by
  obtain ⟨X,hx⟩ := Protected.core P h hs (Shore.down hd t.red.1) t.red.2.1
  exact ⟨X,(block_iff_robust _ _).mpr hx⟩

theorem need_of_no_block (t : Trim G H p a x y) (hd : Subcubic G)
    (hne : p ≠ a) (P : Chains H (Core H p a) E)
    (hn : ¬ ∃ X, Cut.Block P.closed.graph X) :
    ∀ b, p ≠ b → a ≠ b → ∃ S, p ∉ S ∧ a ∉ S ∧ b ∈ S ∧ d H S = 2 := by
  intro b hb ha
  by_contra! hh
  apply hn
  have A : ({p,a,b} : Finset V).card = 3 := by simp [hne,hb,ha]
  apply block_of_protected t hd P A.ge
  intro S he i hi j hj hi' hj'
  have h₂ := t.red.2.1 S _ (mem_univ _) hi' _ (mem_univ _) hj'
  simp only [mem_insert,mem_singleton] at hi hj
  by_contra! hh'
  have eq : d H S = 2 := by omega
  by_cases h : p ∈ S
  · exact hh Sᶜ (by simp [h]) (by simp; tauto) (by simp;grind) (by rw [Shore.flip,eq])
  exact hh S h (by tauto) (by grind) eq

theorem chains_trim (t : Trim G H p a x y) (hd : Subcubic G) (hne : p ≠ a) :
    ∃ (E : Type) (_ : Fintype E), Nonempty (Chains H (Core H p a) E) :=
  build_chains (K:=Core H p a) t.red.2.1 (Shore.down hd t.red.1) hne t.red.2.2.1
    (.inl rfl) (.inr (.inl rfl)) (fun _ he => Or.inr (Or.inr he))

/-- Both structural certificates used in the red-ring alternative follow
from the absence of a block in this one suppressed graph. -/
theorem trim_checked (t : Trim G H p a x y) (hd : Subcubic G) (hne : p ≠ a)
    (P : Chains H (Core H p a) E) (hn : ¬ ∃ X, Cut.Block P.closed.graph X) :
    (∀ b, p ≠ b → a ≠ b → ∃ S, p ∉ S ∧ a ∉ S ∧ b ∈ S ∧ d H S = 2) ∧
    ∃ f, Darts H p a f := by
  obtain ⟨c,hc⟩ := Cut.bipartite (kernel_trim t hne P) hn
  exact ⟨need_of_no_block t hd hne P hn,darts_of_coloured P c hc⟩

end Poly.Red
