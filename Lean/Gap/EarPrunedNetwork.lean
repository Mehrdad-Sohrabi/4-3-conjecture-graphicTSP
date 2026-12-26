import Gap.EarAdvance
import Gap.PruneNetwork
import Gap.PruneForest

/-! # The reached network of a pruned tree

The pruned network is already connected by descent to its unique sink.
Its directed edges are distinct as unordered pairs. This permits
choosing one physical quotient label per edge, giving priority to
prescribed tree edges.
-/
noncomputable section
namespace Gap.Links.Tree.Augmented
open Finset Labelled
open scoped Classical
variable {W U E : Type} [Fintype U] [Fintype E]
    {B : Tree W} {D : W → Prop} {G : SimpleGraph W} (A : B.Augmented D G U E)

def init (k : W) : ℕ :=
  if h : ∃ u, A.p u = k then A.level h.choose else 0

lemma init_eq (u : U) : A.init (A.p u) = A.level u := by
  have h : ∃ v, A.p v = A.p u := ⟨u,rfl⟩
  rw [init,dite_eq_left h,A.injective h.choose_spec]

lemma goes (u : U) (h : A.p u ≠ B.root) : ∃ e, A.a e = u := by
  by_cases hk : B.Kept D (A.p u)
  · obtain ⟨e,he,_⟩ := A.tree _ hk h
    exact ⟨e,A.injective he⟩
  exact (A.remote _ hk).exists

lemma agrees (c : W → Prop) (hc : ∀ e, c (A.p (A.a e)) ↔ c (A.p (A.b e))) (u : U) :
    c (A.p u) ↔ c B.root := by
  by_cases h : A.p u = B.root
  · rw [h]
  obtain ⟨e,rfl⟩ := A.goes _ h
  exact (hc e).trans (agrees c hc (A.b e))
termination_by A.level u
decreasing_by have := A.ordered e; grind

lemma least (u : U) : A.init B.root ≤ A.level u := by
  by_cases h : A.p u = B.root
  · rw [← h,A.init_eq]
  obtain ⟨e,rfl⟩ := A.goes _ h
  exact le_trans (least (A.b e)) (A.ordered e).le
termination_by A.level u
decreasing_by have := A.ordered e; grind

lemma tail_ne (e : E) : A.p (A.a e) ≠ B.root := by
  intro h
  have hl := A.least (A.b e)
  rw [← h,A.init_eq] at hl
  exact (A.ordered e).not_ge hl

lemma out_two (u : U) : (Labelled.exits A.a u).card ≤ 2 := by
  by_cases hn : A.p u = B.root
  · have h : Labelled.exits A.a u = ∅ := eq_empty_iff_forall_notMem.mpr
      (fun e he => A.tail_ne e ((congrArg A.p (mem_filter.mp he).2).trans hn))
    simp [h]
  by_cases hk : B.Kept D (A.p u)
  · obtain ⟨e,he⟩ := A.goes _ hn
    have hm : e ∈ Labelled.exits A.a u := mem_filter.mpr ⟨mem_univ _,he⟩
    have hh : ((Labelled.exits A.a u).erase e).card ≤ 1 := by
      apply card_le_one.mpr
      intro d hd f hf
      obtain ⟨hde,hd⟩ := mem_erase.mp hd
      obtain ⟨hfe,hf⟩ := mem_erase.mp hf
      exact A.trunk u hk hn e d f he (mem_filter.mp hd).2 (mem_filter.mp hf).2 hde.symm hfe.symm
    rw [← card_erase_add_one hm]
    omega
  apply le_trans _ (by decide : 1 ≤ 2)
  apply card_le_one.mpr
  intro e he d hd
  exact (A.remote _ hk).unique (mem_filter.mp he).2 (mem_filter.mp hd).2

variable [Fintype W] [DecidableEq W]

def late := (univ.image A.p)ᶜ

lemma visited (u : U) : A.p u ∉ A.late := by simp [late,mem_image_of_mem A.p (mem_univ u)]

lemma of_visited {k : W} (h : k ∉ A.late) : ∃ u, A.p u = k := by
  have : k ∈ univ.image A.p := by simpa [late] using h
  obtain ⟨u,_,he⟩ := mem_image.mp this
  exact ⟨u,he⟩

lemma kept {k : W} (h : B.Kept D k) : k ∉ A.late := by
  obtain ⟨u,rfl⟩ := A.contains _ h
  exact A.visited _

end Gap.Links.Tree.Augmented

namespace Gap.Cover
open Finset Links Ear Contraction
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

structure Trunk (C : Cover G) (P : Plan C.packing G) (X : Wiring C.packing G)
    (T : Finset C.Piece) : Prop where
  kept : ∀ k, P.tree.Kept C.mandatory k → k ∉ T
  root : X.outs P.tree.root = ∅
  down : ∀ k ∉ T, X.Down k
  counts : ∀ k ∉ T, k ≠ P.tree.root → 1 ≤ (X.outs k).card ∧ (X.outs k).card ≤ 2
  remote : ∀ k ∉ T, ¬ P.tree.Kept C.mandatory k → (X.outs k).card = 1
  carries : ∀ k, P.tree.Kept C.mandatory k → k ≠ P.tree.root →
    ∃ d : ↥X.labels, X.start d = P.lower k ∧ X.stop d = P.upper k
  classified : X.Classified T
  protected_plain : X.Protected T

end Gap.Cover
