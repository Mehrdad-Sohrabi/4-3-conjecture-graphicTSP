import Gap.AdaptiveScheme

/-! # The strict two-terminal bound for a primitive completed kernel

The input is just the subdivision of the kernel with its dummy
removed. Both the cycles and the order are constructed in the proof.
-/
noncomputable section
namespace Gap.Adaptive.Network
open Finset GraphicTSP GraphicTSP.Matching Labelled Peripheral Terminal
open scoped Classical
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {G : SimpleGraph V}
    {J : MGraph} {φ : E → J.Edge} {z c : ℕ} {b : J.Edge}
    {S T : Finset ℕ} {v s t : V} {i : ℕ} {N : Network G J (· ≠ b) φ}

omit [Fintype V] in
lemma dummy_ends (h : Primitive J) (hb : Joins b z c) (ht : N.base t = some c) :
    Ends N t z c := by
  have hi := (Obstruction.incident_ends hb z).mpr (.inl rfl)
  refine ⟨ht,fun f hf => (not_not.mp hf).symm ▸ hi,?_⟩
  intro u hu
  obtain ⟨hz,hs⟩ := N.nodes u z hu
  have he : univ.filter (fun f => f ≠ b ∧ J.Incident f z) = (star J z).erase b := by
    ext f; simp [Peripheral.star]
  rw [same_size hs,he,card_erase_of_mem (mem_star.mpr hi),show (star J z).card = 3 from h.cubic _ hz]

omit [Fintype V] in
lemma dummy_node (h : Primitive J) (hb : Joins b z c) (hs : N.base s = some z)
    (ht : N.base t = some c) (hv : N.base v = some i) :
    let U := inc (aug N.a t) (aug N.d s) v
    Fibre J (aug φ b) U ∧ U.card = 3 := by
  let U := inc (aug N.a t) (aug N.d s) v
  obtain ⟨hi,hm,hinj,hsur⟩ := N.nodes _ _ hv
  have hm' (e) : some e ∈ U ↔ e ∈ inc N.a N.d v := by
    unfold U; rw [inc,inc,mem_filter,mem_filter];simp [aug]
  have hn : none ∈ U ↔ J.Incident b i := by
    unfold U; rw [inc,mem_filter,Obstruction.incident_ends hb];simp only [mem_univ,true_and,aug]
    constructor
    · rintro (he|he) <;> subst v <;> grind
    · rintro (rfl|rfl)
      · exact Or.inr (N.unique _ _ _ hs hv)
      · exact Or.inl (N.unique _ _ _ ht hv)
  apply completed h hi
  change Set.BijOn (aug φ b) (↑U) _
  refine ⟨?_,?_,?_⟩
  · rintro (_|e) he
    · exact hn.mp he
    · exact (hm ((hm' _).mp he)).2
  · rintro (_|e) he (_|g) hg heq
    · rfl
    · exact ((N.runs _) (Eq.symm heq)).elim
    · exact ((N.runs _) heq).elim
    · exact congrArg some (hinj ((hm' _).mp he) ((hm' _).mp hg) heq)
  · intro f hf
    by_cases hfb : f = b
    · subst f
      exact ⟨none,hn.mpr hf,rfl⟩
    obtain ⟨e,he,heq⟩ := hsur (show f ∈ {f | f ≠ b ∧ J.Incident f i} from ⟨hfb,hf⟩)
    exact ⟨some e,(hm' _).mpr he,heq⟩

theorem two_completion (B : Ends N t z c) (A : Zones J b z c S T)
    (P : Plan J z c S T) (K : Choices J z c S T) (hs : N.base s = some z) :
    TwoCompletion (variations B A P K) s b := by
  intro x y v
  let r := P.rank x y
  have eq : inc (aug (N.tail r) t) (aug (N.head r) s) v = inc (aug N.a t) (aug N.d s) v := by
    ext e
    rw [inc,inc,mem_filter,mem_filter]
    cases e with
    | none => rfl
    | some e =>
      have := N.edge r e
      simp only [aug]
      grind
  change Fibre J (aug φ b) (inc (aug (N.tail r) t) (aug (N.head r) s) v) ∧
    ((exits (N.tail r) v).card = 2 → (inc (aug (N.tail r) t) (aug (N.head r) s) v).card = 3)
  rw [eq]
  cases hv : N.base v with
  | some i =>
    obtain ⟨hf,hc⟩ := dummy_node A.kernel A.port hs B.sink hv
    exact ⟨hf,fun _ => hc⟩
  | none =>
    have hs' : s ≠ v := by intro he; subst v;rw [hs] at hv;contradiction
    have ht' : t ≠ v := by intro he; subst v;rw [B.sink] at hv;contradiction
    refine ⟨inner_lift hv some (Option.some_injective _) (fun _ => rfl) ?_,?_⟩
    · ext e
      rw [inc,mem_filter]
      cases e <;> simp [inc,aug,hs',ht']
    · rw [N.inner_exits r hv]
      simp

/-- Section 8, equation (3). The physical graph can subdivide any set
of kernel labels, including labels on either moving path. -/
theorem two_terminal (N : Network G J (· ≠ b) φ) (h : Primitive J)
    (hs : SimpleStars J) (hc : ThreeConnected J) (hb : Joins b z c)
    (hstart : N.base s = some z) (hend : N.base t = some c) :
    ∃ a o, Tour G a ∧ OpenTour G s t o ∧
      length a + 2 * length o ≤ 4 * (Fintype.card V : ℝ) - 6 := by
  have B := dummy_ends h hb hend
  obtain ⟨S,T,A,P,K,save⟩ := adaptive B h hs hc hb
  exact save.two_terminal (two_completion B A P K hstart)

end Gap.Adaptive.Network
