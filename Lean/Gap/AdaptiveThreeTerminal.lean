import Gap.AdaptiveTwoTerminal

/-! # The strict three-terminal bound for a primitive hub completion -/
noncomputable section
namespace Gap.Adaptive.Network
open Finset GraphicTSP GraphicTSP.Matching Labelled Peripheral Terminal
open scoped Classical
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {G : SimpleGraph V}
    {J : MGraph} {φ : E → J.Edge} {z c : ℕ} {b : J.Edge}
    {S T : Finset ℕ} {v s r t : V} {i : ℕ} {N : Network G J (fun f => ¬ J.Incident f z) φ}
    {spoke : Fin 3 → J.Edge}

/-- The omitted vertex is the hub. Its three neighbours correspond
to the three physical terminals in the specified order. -/
structure Spokes (N : Network G J (fun f => ¬ J.Incident f z) φ)
    (s r t : V) (spoke : Fin 3 → J.Edge) : Prop where
  absent : ∀ v, N.base v ≠ some z
  complete : Function.Injective spoke ∧ ∀ f, J.Incident f z ↔ ∃ k, spoke k = f
  endpoint : ∀ k, ∃ i, N.base (![s,r,t] k) = some i ∧ Joins (spoke k) z i

namespace Spokes
variable (H : Spokes N s r t spoke)
include H

omit [Fintype V] in
lemma at_terminal (hv : N.base v = some i) (k : Fin 3) :
    ![s,r,t] k = v ↔ J.Incident (spoke k) i := by
  obtain ⟨j,hj,he⟩ := H.endpoint k
  have hn : i ≠ z := fun he => H.absent v (he ▸ hv)
  rw [Obstruction.incident_ends he]
  constructor
  · intro he
    rw [he,hv] at hj
    exact Or.inr (Option.some.inj hj)
  · rintro (hi|hi)
    · exact (hn hi).elim
    exact N.unique _ _ _ hj (hi ▸ hv)

omit [Fintype V] in
lemma hub (h : Primitive J) :
    Fibre J (Sum.elim φ spoke) (inc (Hub.src N.a) (Hub.dst N.d s r t) none) := by
  obtain ⟨i,_,hi⟩ := H.endpoint 0
  have hz := (Obstruction.vertices h.wf hi).1
  apply (completed h hz ?_).1
  let U := inc (Hub.src N.a) (Hub.dst N.d s r t) none
  have hn (e : E) : Sum.inl e ∉ U := by
    unfold U; rw [inc,mem_filter]; simp [Hub.src,Hub.dst]
  have hi (k : Fin 3) : Sum.inr k ∈ U := by
    unfold U; rw [inc,mem_filter]; simp [Hub.src]
  refine ⟨?_,?_,?_⟩
  · rintro (e|k) he
    · exact (hn e he).elim
    exact (H.complete.2 _).mpr ⟨k,rfl⟩
  · rintro (e|k) he (g|l) hg heq
    · exact (hn e he).elim
    · exact (hn e he).elim
    · exact (hn g hg).elim
    · exact congrArg Sum.inr (H.complete.1 heq)
  · intro f hf
    obtain ⟨k,hk⟩ := (H.complete.2 f).mp hf
    exact ⟨Sum.inr k,hi _,hk⟩

omit [Fintype V] in
lemma node (h : Primitive J) (hv : N.base v = some i) :
    let U := inc (Hub.src N.a) (Hub.dst N.d s r t) (some v)
    Fibre J (Sum.elim φ spoke) U ∧ U.card = 3 := by
  let U := inc (Hub.src N.a) (Hub.dst N.d s r t) (some v)
  obtain ⟨hi,hm,hinj,hsur⟩ := N.nodes _ _ hv
  have he (e) : Sum.inl e ∈ U ↔ e ∈ inc N.a N.d v := by
    unfold U; rw [inc,inc,mem_filter,mem_filter];simp [Hub.src,Hub.dst]
  have hk (k) : Sum.inr k ∈ U ↔ J.Incident (spoke k) i := by
    unfold U; rw [inc,mem_filter,← H.at_terminal hv];simp [Hub.src,Hub.dst]
  have distinct (e k) : φ e ≠ spoke k := fun heq =>
    N.runs e ((H.complete.2 _).mpr ⟨k,heq.symm⟩)
  apply completed h hi
  change Set.BijOn (Sum.elim φ spoke) (↑U) _
  refine ⟨?_,?_,?_⟩
  · rintro (e|k) h'
    · exact (hm ((he e).mp h')).2
    · exact (hk _).mp h'
  · rintro (e|k) h₁ (g|l) h₂ heq
    · exact congrArg Sum.inl (hinj ((he _).mp h₁) ((he _).mp h₂) heq)
    · exact (distinct e l heq).elim
    · exact (distinct g k heq.symm).elim
    · exact congrArg Sum.inr (H.complete.1 heq)
  · intro f hf
    by_cases hz : J.Incident f z
    · obtain ⟨k,rfl⟩ := (H.complete.2 _).mp hz
      exact ⟨Sum.inr k,(hk _).mpr hf,rfl⟩
    obtain ⟨e,he',heq⟩ := hsur (show f ∈ {f | ¬J.Incident f z ∧ J.Incident f i} from ⟨hz,hf⟩)
    exact ⟨Sum.inl e,(he _).mpr he',heq⟩

omit [Fintype V] in
lemma interior (hv : N.base v = none) :
    Fibre J (Sum.elim φ spoke) (inc (Hub.src N.a) (Hub.dst N.d s r t) (some v)) := by
  refine inner_lift hv Sum.inl Sum.inl_injective (fun _ => rfl) ?_
  ext j
  rw [inc,mem_filter]
  cases j with
  | inl e => simp [Hub.src,Hub.dst,inc]
  | inr k =>
    obtain ⟨i,hi,_⟩ := H.endpoint k
    have hn : ![s,r,t] k ≠ v := by intro he; rw [he,hv] at hi; contradiction
    simp [Hub.src,Hub.dst,hn]

theorem completion (B : Ends N t z c) (A : Zones J (spoke 2) z c S T)
    (P : Plan J z c S T) (K : Choices J z c S T) :
    ThreeCompletion (variations B A P K) s r spoke := by
  intro x y
  let ρ := P.rank x y
  have eq : inc (Hub.src (N.tail ρ)) (Hub.dst (N.head ρ) s r t) =
      inc (Hub.src N.a) (Hub.dst N.d s r t) := by
    funext u
    ext e
    rw [inc,inc,mem_filter,mem_filter]
    cases e with
    | inr j => rfl
    | inl e =>
      have := N.edge ρ e
      simp only [Hub.src,Hub.dst,Sum.elim_inl,Function.comp_apply]
      grind
  dsimp only [variations,order]
  rw [eq]
  constructor
  · rintro (_|v)
    · exact H.hub A.kernel
    cases hv : N.base v with
    | none => exact H.interior hv
    | some i => exact (H.node A.kernel hv).1
  · intro v hv
    cases he : N.base v with
    | none => exact (by rw [N.inner_exits ρ he] at hv; contradiction)
    | some i => exact (H.node A.kernel he).2

end Spokes

/-- Section 8, equation (4), for arbitrary subdivisions with three
distinct terminals at the neighbours of the deleted hub. -/
theorem three_terminal (N : Network G J (fun f => ¬ J.Incident f z) φ)
    (h : Primitive J) (hs : SimpleStars J) (hc : ThreeConnected J)
    (H : Spokes N s r t spoke) (hsr : s ≠ r) (hst : s ≠ t) (hrt : r ≠ t) :
    ∃ x y z, OpenTour G s r x ∧ OpenTour G s t y ∧ OpenTour G r t z ∧
      length x + length y + length z ≤ 4 * (Fintype.card V : ℝ) - 6 := by
  obtain ⟨c,hc',hb⟩ := H.endpoint 2
  have B : Ends N t z c := ⟨hc',fun _ hf => not_not.mp hf,fun v hv => (H.absent _ hv).elim⟩
  obtain ⟨S,T,A,P,K,save⟩ := adaptive B h hs hc hb
  exact save.three_terminal (H.completion B A P K) hsr hst hrt

end Gap.Adaptive.Network
