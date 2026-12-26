import Gap.AdaptiveFavourable

/-! # Physical terminal completions for a family on any cubic kernel -/
noncomputable section
namespace Gap.Adaptive.Flexible
open Finset GraphicTSP GraphicTSP.Matching Labelled Peripheral Terminal Network
open scoped Classical
variable {V E X Y : Type} [Fintype V] [Fintype E] [DecidableEq V] {G : SimpleGraph V}
    {J : MGraph} {φ : E → J.Edge} {z c : ℕ} {b : J.Edge} {v s r t : V} {i : ℕ}

omit [Fintype V] [Fintype E] [DecidableEq V] in
lemma full_star {A : Finset E} (h : Regular J) (hi : i ∈ J.verts)
    (ha : Set.BijOn φ (↑A) {f | J.Incident f i}) :
    Fibre J φ A ∧ A.card = 3 := by
  have heq := (same_size ha).trans (h.cubic i hi)
  exact ⟨Or.inr ⟨heq,i,hi,ha⟩,heq⟩

section
variable {N : Network G J (· ≠ b) φ}

omit [Fintype V] in
lemma regular_ends (h : Regular J) (hb : Joins b z c) (ht : N.base t = some c) :
    Ends N t z c := by
  have hi := (Obstruction.incident_ends hb z).mpr (.inl rfl)
  refine ⟨ht,fun f hf => (not_not.mp hf).symm ▸ hi,?_⟩
  intro u hu
  obtain ⟨hz,hs⟩ := N.nodes u z hu
  have he : univ.filter (fun f => f ≠ b ∧ J.Incident f z) = (star J z).erase b := by
    ext f; simp [Peripheral.star]
  rw [same_size hs,he,card_erase_of_mem (mem_star.mpr hi),show (star J z).card = 3 from h.cubic _ hz]

omit [Fintype V] in
lemma regular_node (h : Regular J) (hb : Joins b z c) (hs : N.base s = some z)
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
  apply full_star h hi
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

theorem two_completion (B : Ends N t z c) (h : Regular J) (hb : Joins b z c)
    (F : Family J z c X Y) (hz : z ∈ J.verts) (hs : N.base s = some z) :
    TwoCompletion (adapt B h F b hz) s b := by
  intro x y v
  let r := (F.place x y).rank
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
    obtain ⟨hf,hc⟩ := regular_node h hb hs B.sink hv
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

theorem two_family (N : Network G J (· ≠ b) φ) (h : Regular J) (hb : Joins b z c)
    (hstart : N.base s = some z) (hend : N.base t = some c)
    (F : Family J z c X Y) (hg : Favourable F.C F.D) :
    ∃ a o, Tour G a ∧ OpenTour G s t o ∧
      length a + 2 * length o ≤ 4 * (Fintype.card V : ℝ) - 6 := by
  have B := regular_ends h hb hend
  have hz := (Obstruction.vertices h.wf hb).1
  exact (saving (adapt B h F b hz) hg).two_terminal (two_completion B h hb F hz hstart)
end

section
variable {N : Network G J (fun f => ¬ J.Incident f z) φ} {spoke : Fin 3 → J.Edge}
variable (H : Spokes N s r t spoke)
include H

omit [Fintype V] in
lemma hub (h : Regular J) :
    Fibre J (Sum.elim φ spoke) (inc (Hub.src N.a) (Hub.dst N.d s r t) none) := by
  obtain ⟨i,_,hi⟩ := H.endpoint 0
  have hz := (Obstruction.vertices h.wf hi).1
  apply (full_star h hz ?_).1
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
lemma node (h : Regular J) (hv : N.base v = some i) :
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
  apply full_star h hi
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

theorem three_completion (B : Ends N t z c) (h : Regular J)
    (F : Family J z c X Y) (hz : z ∈ J.verts) :
    ThreeCompletion (adapt B h F (spoke 2) hz) s r spoke := by
  intro x y
  let ρ := (F.place x y).rank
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
  dsimp only [adapt,order]
  rw [eq]
  constructor
  · rintro (_|v)
    · exact hub H h
    cases hv : N.base v with
    | none => exact H.interior hv
    | some i => exact (node H h hv).1
  · intro v hv
    cases he : N.base v with
    | none => exact (by rw [N.inner_exits ρ he] at hv; contradiction)
    | some i => exact (node H h he).2

theorem three_family (h : Regular J) (hz : z ∈ J.verts) (hend : N.base t = some c)
    (hsr : s ≠ r) (hst : s ≠ t) (hrt : r ≠ t) (F : Family J z c X Y) (hg : Favourable F.C F.D) :
    ∃ x y z, OpenTour G s r x ∧ OpenTour G s t y ∧ OpenTour G r t z ∧
      length x + length y + length z ≤ 4 * (Fintype.card V : ℝ) - 6 := by
  have B : Ends N t z c := ⟨hend,fun _ hf => not_not.mp hf,fun v hv => (H.absent _ hv).elim⟩
  exact (saving (adapt B h F (spoke 2) hz) hg).three_terminal (three_completion H B h F hz)
    hsr hst hrt

end
end Gap.Adaptive.Flexible
