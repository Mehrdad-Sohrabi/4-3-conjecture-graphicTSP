import Gap.EarReady

/-! # The attachment lemma on the labelled quotient

A connected, bridgeless earlier auxiliary graph may be extended across
any unreached set of ordinary members of a cover. The construction
records its order, disjoint labels and final effective sites. The
physical realization of the internal price cases is separate.
-/
noncomputable section
namespace Gap.Ear
open Finset Links Separation Labelled
open scoped Classical
variable {V E : Type} [DecidableEq V] {L : Ends V E} {T : Finset V}
  {F O J : Finset E} {R : Rims L} {old : Requests V E}

structure Earlier (L : Ends V E) (T : Finset V) (O : Finset E) : Prop where
  root : ∃ x, x ∉ T
  old : ∀ e ∈ O, L.a e ∉ T ∧ L.b e ∉ T
  conn : ∀ c : V → Prop, (∀ e ∈ O, Same L c e) → ∀ x ∉ T, ∀ y ∉ T, c x ↔ c y
  solid : noBridge (startF L O) (stopF L O)

omit [DecidableEq V] in
lemma Earlier.prior (h : Earlier L T O) (ho : O ⊆ F) : Prior L T F := by
  intro q hq c hc
  exact h.conn c fun e he => hc _ (ho he)
    (ne_of_mem_of_not_mem hq (h.old e he).1).symm (ne_of_mem_of_not_mem hq (h.old e he).2).symm

variable [Fintype V]

lemma Earlier.finish (h : Earlier L T O) (hs : Solid L T T J)
    (ho : O ⊆ F) (hj : J ⊆ F) (c : V → Prop) (d : E)
    (hc : ∀ e ∈ F, e ≠ d → Same L c e) : ∀ u v, c u ↔ c v := by
  obtain ⟨y,hy⟩ := h.root
  have hold : ∀ i ∉ T, ∀ j ∉ T, c i ↔ c j := by
    apply h.conn
    intro e he
    exact pass h.solid (e := Subtype.val) Subtype.val_injective c d
      (fun i hi => hc _ (ho i.property) hi) ⟨e,he⟩
  have same (i : V) : c i ↔ c y := by
    by_cases hi : i ∈ T
    · exact hs c d hold (fun e he => hc _ (hj he)) i hi _ hy
    exact hold _ hi _ hy
  exact fun i j => (same i).trans (same j).symm

lemma Earlier.bridgeless (h : Earlier L T O) (hs : Solid L T T J)
    (ho : O ⊆ F) (hj : J ⊆ F) : noBridge (startF L F) (stopF L F) := by
  intro S e ha hb
  by_contra! hn
  refine hb ((h.finish hs ho hj (· ∈ S) e.val ?_ _ _).mp ha)
  intro d hd hne
  have hh := hn ⟨d,hd⟩ (fun eq => hne (congrArg Subtype.val eq))
  simp only [startF,stopF] at hh
  change L.a d ∈ S ↔ L.b d ∈ S
  tauto

variable [Fintype E]

/-- Labels B are newly introduced, O belongs to the earlier network.
    All effective-site tests refer to O ∪ B. -/
structure Attachment (R : Rims L) (T : Finset V) (O B : Finset E)
    (ask : Requests V E) : Prop where
  disjoint : Disjoint O B
  ready : ∃ old, Ready R (O ∪ B) T old B
  solid : Solid L T T B
  connected : ∀ c : V → Prop, (∀ e ∈ O ∪ B, Same L c e) → ∀ i j, c i ↔ c j
  bridgeless : noBridge (startF L (O ∪ B)) (stopF L (O ∪ B))
  request : ∀ K, Private (graph L) Tᶜ K → Request L K (ask K) → RouteOut L K (ask K) B

theorem attach (hl : ∀ e, L.a e ≠ L.b e) (ha : Access L T)
    (hR : ∀ x ∈ T, Adequate (R x)) (h : Earlier L T O) (ask : Requests V E) :
    ∃ B, Attachment R T O B ask := by
  obtain ⟨old,B,ht,hs,hi,hr⟩ := ordinary hl ha hR ask
  have ho : O ⊆ O ∪ B := subset_union_left
  have hb : B ⊆ O ∪ B := subset_union_right
  refine ⟨B,disjoint_left.mpr ?_,⟨_,ht.ready hl (h.prior ho) hb⟩,hs,?_,
    h.bridgeless hs ho hb,hr⟩
  · intro e he he'
    exact (hi _ he').elim (h.old e he).1 (h.old e he).2
  intro c hc
  obtain ⟨y,hy⟩ := h.root
  have he (x) : c x ↔ c y := by
    by_cases hx : x ∈ T
    · obtain ⟨d,_,_⟩ := ha T Subset.rfl ⟨x,hx⟩
      exact h.finish hs ho hb c d (fun _ he _ => hc _ he) _ _
    exact h.conn c (fun _ he => hc _ (ho he)) _ hx _ hy
  exact fun i j => (he i).trans (he j).symm

/-- The common BSS parity law on the still-contracted members. -/
theorem Attachment.parity {ask : Requests V E} (h : Attachment R T O J ask)
    (hl : ∀ e, L.a e ≠ L.b e) :
    let F := O ∪ J
    ∃ (I : Type) (_ : Fintype I) (p : I → ℝ) (B : I → ↥F → Bool),
      (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧
      (∀ i v, let S := inc (startF L F) (stopF L F) v
              Even (S.filter fun e => B i e).card ∧
                (S.card = 3 → (S.filter fun e => B i e).card = 2)) ∧
      ∀ e, (∑ i, if B i e then p i else 0) = 2 / 3 :=
  Labelled.parity _ _ (fun e => hl e.val) h.bridgeless

end Gap.Ear

namespace Gap.Cover
open Ear Contraction
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (C : Cover G)

/-- Structural ordinary attachment, specialized to the actual graph
    and cycle members of a cover. -/
theorem ordinary_attachment (hg : TwoConnected G) (hn : 3 ≤ Fintype.card V)
    (T : Finset C.Piece) (ho : ∀ A ∈ T, C.Ordinary A)
    (O : Finset (Edge C.packing G)) (h : Earlier C.exterior T O)
    (ask : Requests C.Piece (Edge C.packing G)) :
    ∃ B, Attachment C.coordinates T O B ask := by
  refine Ear.attach Contraction.loopless (host_access (hg.connected hn) h.root) ?_ h ask
  intro A hA
  rw [C.coordinates_ordinary (ho _ hA)]
  obtain ⟨D,hD⟩ := h.root
  obtain ⟨z,rfl⟩ := Contraction.onto C.packing D
  exact (C.ordinary_wheel (ho _ hA)).adequate hg ⟨z,(ne_of_mem_of_not_mem hA hD).symm⟩

end Gap.Cover
