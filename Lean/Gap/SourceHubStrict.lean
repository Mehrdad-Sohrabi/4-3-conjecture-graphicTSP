import Gap.SourceHubCut

/-! The uncontracted physical hypotheses needed for the three-terminal
inequality, and their transfer to a primitive completed kernel. -/
noncomputable section
namespace Gap.Source.Chains
open Finset Labelled GraphicTSP Adaptive Slots Shore Adaptive.Obstruction GraphicTSP.Matching
open scoped Classical
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {G : SimpleGraph V} {K : V → Prop}
variable (P : Chains G K E) {T : Fin 3 → Node K}

def value (G : SimpleGraph V) (T : Fin 3 → Node K) (A : Finset V) :=
  (∑ k, if (T k).val ∈ A then 1 else 0) + d G A

structure HubPiece (G : SimpleGraph V) (T : Fin 3 → Node K) : Prop where
  inj : Function.Injective T
  degree : ∀ i, (∑ k, if T k = i then 1 else 0) + (neigh G i.val).card = 3
  low : ∀ A : Finset V, ∀ i : Node K, i.val ∈ A → 3 ≤ value G T A
  high : ∀ A : Finset V, A ≠ univ → ∀ i j : Node K, i.val ∈ A → j.val ∈ A →
    i ≠ j → 4 ≤ value G T A

theorem ordinary {i : ℕ} (hi : i ∈ (P.hub T).graph.verts) (hz : i ≠ center K) :
    ∃ j : Node K, named j = i := by
  obtain ⟨(_|j),rfl⟩ := (P.hub T).onto _ hi
  · exact (hz rfl).elim
  exact ⟨j,rfl⟩

variable (h : HubPiece G T)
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
    exact P.lower h _ sdiff_subset ⟨i,mem_sdiff.mpr ⟨List.mem_toFinset.mpr hi,hi'⟩⟩
      (fun hh => (mem_sdiff.mp hh).2 hz)
  exact P.lower h _ hu hn hz

theorem no_three (U : Finset ℕ) (ha : center K ∉ U) :
    ¬ ThreeShore (P.hub T).graph U := by
  rintro ⟨hu,hl,hr,hc⟩
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp hl
  obtain ⟨v,rfl⟩ := P.ordinary (List.mem_toFinset.mp (hu hi)) (ne_of_mem_of_not_mem hi ha)
  obtain ⟨w,rfl⟩ := P.ordinary (List.mem_toFinset.mp (hu hj)) (ne_of_mem_of_not_mem hj ha)
  have hne : P.pull U ≠ univ := by
    intro he
    have hs : (P.hub T).graph.verts.toFinset \ U ⊆ {center K} := by
      intro z hz
      obtain ⟨hm,hn⟩ := mem_sdiff.mp hz
      by_contra hh
      obtain ⟨i,rfl⟩ := P.ordinary (List.mem_toFinset.mp hm) (mt mem_singleton.mpr hh)
      exact hn ((P.mem_pull i U).mp (by rw [he];simp))
    have := card_le_card hs
    rw [card_singleton] at this
    omega
  have hb := (h.high _ hne v w ((P.mem_pull _ U).mpr hi) ((P.mem_pull _ U).mpr hj)
    (fun e => hij (congrArg named e))).trans (P.transport T U ha)
  omega

theorem primitiveHub : Primitive (P.hub T).graph := by
  apply (P.cubicHub h).primitive
  intro U hu
  by_cases hz : center K ∈ U
  · refine P.no_three h _ (fun hh => (mem_sdiff.mp hh).2 hz) ⟨sdiff_subset,hu.2.2.1,?_,?_⟩
    · rw [Finset.sdiff_sdiff_eq_self hu.1]; exact hu.2.1
    rw [boundary_complement (P.wfHub T)]
    exact hu.2.2.2
  exact P.no_three h U hz hu

theorem hub_size : 3 ≤ (P.hub T).graph.verts.toFinset.card := by
  have hm : (univ : Finset (Fin 3)).card = 3 := by simp
  apply le_trans hm.ge
  exact card_le_card_of_injOn (named ∘ T) (fun i _ =>
    List.mem_toFinset.mpr ((P.hub T).mem (some (T i)))) (named_inj.comp h.inj).injOn

theorem hub_strict (P : Chains G K E) :
    ∃ m n o, OpenTour G (T 0).val (T 1).val m ∧ OpenTour G (T 0).val (T 2).val n ∧
      OpenTour G (T 1).val (T 2).val o ∧
      length m + length n + length o ≤ 4 * (Fintype.card V : ℝ) - 6 := by
  have hinj := Subtype.val_injective.comp h.inj
  have H := P.cubicHub h
  exact (P.networkHub T).three_terminal (P.primitiveHub h) (H.simple (P.hub_size h))
    H.three (P.spokes T) (hinj.ne (by decide : (0 : Fin 3) ≠ 1))
    (hinj.ne (by decide : (0 : Fin 3) ≠ 2)) (hinj.ne (by decide : (1 : Fin 3) ≠ 2))

end Gap.Source.Chains
