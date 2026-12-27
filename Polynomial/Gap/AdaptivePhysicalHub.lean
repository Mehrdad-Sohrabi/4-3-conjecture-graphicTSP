import Gap.AdaptiveOneStrict
import Gap.SourceFull

/-! # Three distinct degree-two terminals in an unsuppressed graph -/
noncomputable section
namespace Gap.Adaptive.PhysicalHub
open Finset Slots Shore Source Source.Chains GraphicTSP Obstruction GraphicTSP.Matching
open scoped Classical
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {G : SimpleGraph V} {K : V → Prop}
variable (P : Chains G K E) {T : Fin 3 → Node K}

structure Data (G : SimpleGraph V) (T : Fin 3 → Node K) : Prop where
  inj : Function.Injective T
  degree : ∀ i, (∑ k, if T k = i then 1 else 0) + (neigh G i.val).card = 3
  low : ∀ A : Finset V, ∀ i : Node K, i.val ∈ A → 3 ≤ value G T A

variable (h : Data G T)
include h
theorem lower (U : Finset ℕ) (hu : U ⊆ (P.hub T).graph.verts.toFinset)
    (hn : U.Nonempty) (ha : center K ∉ U) : 3 ≤ (boundary (P.hub T).graph U).card := by
  obtain ⟨i,hi⟩ := hn
  obtain ⟨j,rfl⟩ := P.ordinary (List.mem_toFinset.mp (hu hi)) (ne_of_mem_of_not_mem hi ha)
  exact (h.low _ j ((P.mem_pull _ U).mpr hi)).trans (P.transport T U ha)

theorem cubicHub : Cubic3 (P.hub T).graph := by
  refine ⟨P.wfHub _,?_,?_⟩
  · intro i hi
    by_cases hz : i = center K
    · rw [hz,P.degreeHub]
    obtain ⟨j,rfl⟩ := P.ordinary hi hz
    rw [P.degreeAt,h.degree]
  rintro U hu hn ⟨i,hi,hi'⟩
  by_cases hz : center K ∈ U
  · rw [← boundary_complement (P.wfHub T)]
    exact lower P h _ sdiff_subset ⟨i,mem_sdiff.mpr ⟨List.mem_toFinset.mpr hi,hi'⟩⟩
      (fun hh => (mem_sdiff.mp hh).2 hz)
  exact lower P h _ hu hn hz

include P
theorem from_chains :
    ∃ m n o, OpenTour G (T 0).val (T 1).val m ∧ OpenTour G (T 0).val (T 2).val n ∧
      OpenTour G (T 1).val (T 2).val o ∧
      length m + length n + length o ≤ 4 * (Fintype.card V : ℝ) - 6 := by
  have hinj := Subtype.val_injective.comp h.inj
  have H := cubicHub P h
  have size : 4 ≤ (P.hub T).graph.verts.toFinset.card := by
    let F := fun i : Option (Fin 3) => Pack.key (i.map T)
    have inj : Function.Injective F := by
      intro i j he
      have hh : i.map T = j.map T := Pack.inj he
      cases i <;> cases j <;> simp [h.inj.eq_iff] at hh ⊢ ; assumption
    have hh := card_le_card_of_injOn (s:=univ) (t:=(P.hub T).graph.verts.toFinset)
      F (fun i _ => List.mem_toFinset.mpr ((P.hub T).mem (i.map T))) inj.injOn
    simpa using hh
  exact (P.networkHub T).three_terminal_cubic H size (P.spokes T)
    (hinj.ne (by decide : (0 : Fin 3) ≠ 1)) (hinj.ne (by decide : (0 : Fin 3) ≠ 2))
    (hinj.ne (by decide : (1 : Fin 3) ≠ 2))

end Gap.Adaptive.PhysicalHub

namespace Gap.Adaptive
open Finset Slots Shore Source Source.Chains
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- Equation (4) for the physical piece. The final condition is a
three-edge cut bound only on sets containing a cubic vertex and
avoiding all three terminals. -/
theorem three_terminal_graph (T : Fin 3 → V) (hinj : Function.Injective T)
    (hc : ConnectedOn G univ 2) (hd : Subcubic G) (ht : ∀ i, (neigh G (T i)).card = 2)
    (ha : ∀ S : Finset V, (∀ k, T k ∉ S) → ∀ i ∈ S, (neigh G i).card = 3 → 3 ≤ d G S) :
    ∃ m n o, OpenTour G (T 0) (T 1) m ∧ OpenTour G (T 0) (T 2) n ∧
      OpenTour G (T 1) (T 2) o ∧
      length m + length n + length o ≤ 4 * (Fintype.card V : ℝ) - 6 := by
  let K := fun i => (∃ k, T k = i) ∨ (neigh G i).card = 3
  let t := fun k => (⟨T k,Or.inl ⟨k,rfl⟩⟩ : Node K)
  have hi : Function.Injective t := fun _ _ he => hinj (congrArg Subtype.val he)
  obtain ⟨E,inst,⟨P⟩⟩ := build_chains (K:=K) hc hd (hinj.ne (by decide : (0 : Fin 3) ≠ 1))
    (ht _) (t _).property (t _).property (fun _ he => Or.inr he)
  have hp : PhysicalHub.Data G t := by
    refine ⟨hi,?_,?_⟩
    · intro i
      by_cases hh : ∃ k, t k = i
      · obtain ⟨k,rfl⟩ := hh
        rw [show (neigh G (t k).val).card = 2 from ht k]
        simp [hi.eq_iff]
      have hm : (neigh G i.val).card = 3 :=
        i.property.resolve_left (fun ⟨k,hk⟩ => hh ⟨k,Subtype.ext hk⟩)
      simp [hm,not_exists.mp hh]
    intro S i hm
    unfold Chains.value
    change 3 ≤ (∑ k, if T k ∈ S then 1 else 0) + d G S
    rw [← card_filter]
    by_cases hh : ∀ k, T k ∉ S
    · have hu := i.property.resolve_left (fun ⟨k,hk⟩ => hh k (hk.symm ▸ hm))
      exact (ha S hh i.val hm hu).trans (Nat.le_add_left _ _)
    push Not at hh
    obtain ⟨k,hk⟩ := hh
    by_cases hs : S = univ
    · subst S;simp
    obtain ⟨j,hj⟩ : ∃ j, j ∉ S := by by_contra! h;exact hs (eq_univ_of_forall h)
    have hlow := hc _ _ (mem_univ _) hm _ (mem_univ _) hj
    have hpos : 0 < (univ.filter (fun k => T k ∈ S)).card :=
      card_pos.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,hk⟩⟩
    omega
  exact PhysicalHub.from_chains P hp

end Gap.Adaptive
