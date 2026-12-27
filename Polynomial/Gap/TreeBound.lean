import Gap.PlainTour
import Gap.LinksSpanning
import Gap.Reduction

/-! # A four-thirds theorem using only a spanning tree with few leaves

Count only the leaves different from the root. There are no restrictions
on degrees. The price is four per nonroot vertex plus two per leaf, in thirds.
-/
noncomputable section
open Finset
open scoped Classical
namespace Gap
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

structure Rooted (G : SimpleGraph V) where
  p : V → V
  r : V
  depth : V → ℕ
  fixed : p r = r
  dec : ∀ v, v ≠ r → depth (p v) < depth v
  adj : ∀ v, v ≠ r → G.Adj v (p v)

def Rooted.count (T : Rooted G) := (leaves T.p T.r).card

theorem tree_bound (hn : 3 ≤ Fintype.card V) (hg : TwoConnected G) (T : Rooted G) :
    ∃ t, Tour G t ∧ 3 * length t ≤ 4 * ((Fintype.card V : ℝ) - 1) + 2 * T.count := by
  obtain ⟨L,f,hL,hun,hdown,hjump,hcross⟩ :=
    Links.spanning hg hn T.p T.r T.depth T.fixed T.dec T.adj
  let W : Plain G := ⟨T.r,T.p,L,f,T.fixed,T.adj,fun e h => (hL e h).1,hdown,hjump,hun,by
    intro v hv
    obtain ⟨a,b,hab,ha,hb,hc⟩ := hcross v hv
    exact ⟨a,b,ha,hb,hc,hab⟩⟩
  have H := W.tour
  rw [Subsingleton.elim (fun a b : V => Classical.propDecidable (a = b)) (inferInstance : DecidableEq V)] at H
  exact H

theorem tree_floor (hn : 3 ≤ Fintype.card V) (hg : TwoConnected G) (T : Rooted G)
    (hc : (T.count : ℝ) ≤ 2 * (LP G - Fintype.card V)) :
    tsp G ≤ (⌊4 * (LP G - 1) / 3⌋ : ℤ) := by
  obtain ⟨t,ht,hcost⟩ := tree_bound hn hg T
  exact ht.tsp_le.trans (ht.le_floor (by linarith))

def TreeClass (G : SimpleGraph V) : Prop :=
  TwoConnected G ∧ ∃ T : Rooted G, (T.count : ℝ) ≤ 2 * (LP G - Fintype.card V) + 2

theorem tree_class (hn : 3 ≤ Fintype.card V) (h : TreeClass G) :
    ∃ t, Tour G t ∧ 3 * length t ≤ 4 * LP G := by
  obtain ⟨hg,T,hc⟩ := h
  obtain ⟨t,ht,hcost⟩ := tree_bound hn hg T
  exact ⟨t,ht,by linarith⟩

theorem tree_or_sparse_ratio : integralityRatio (fun G => TreeClass G ∨ SparseClass G) = 4/3 := by
  apply integralityRatio_eq
  · intro W _ _ H x hn hx h
    rcases h with h|h
    · obtain ⟨t,ht,hcost⟩ := tree_class (by omega) h
      exact ⟨t,ht,by linarith [hx.LP_le]⟩
    · obtain ⟨t,ht,hcost⟩ := sparse_tour hn hx h
      exact ⟨t,ht,by linarith⟩
  · intro r hr
    exact Theta.subcubic_lower_bound fun H y hn hy hd => hr H y hn hy (Or.inr (Or.inl hd.oneHigh))

end Gap
