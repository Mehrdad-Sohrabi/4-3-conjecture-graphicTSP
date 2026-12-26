import Gap.AdaptiveArcs

/-! # Strict terminal bounds from a fixed contracted layout

Input data are independent of the choice of meeting and branching
points. The incidence hypotheses are tested on the original labels,
including the dummy or the three extra spokes. The local reservation
identity follows by summing the single-label identity over each fibre.
-/

namespace Gap.Adaptive.Levels
open Finset GraphicTSP GraphicTSP.Matching Labelled Terminal
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {G : SimpleGraph V}
variable {s r t : V} {L : Levels G t E} {J : MGraph} {φ : E → J.Edge}

/-- Correspondence of source spares and sink path edges to kernel turns. -/
structure Turns (L : Levels G t E) (J : MGraph) (φ : E → J.Edge) where
  C : L.At L.top → Turn J
  D : L.At L.bottom → Turn J
  spare : ∀ x, ∃ e, L.lower x.val = {e} ∧ φ e = (C x).spare
  pair : ∀ y, ∃ e d, e ≠ d ∧ L.possible y.val = {e,d} ∧
    φ e = (D y).left ∧ φ d = (D y).right

/-- Incidences with the dummy included, before orientation. -/
def TwoStars (L : Levels G t E) (φ : E → J.Edge) (s : V) (dummy : J.Edge) : Prop :=
  ∀ v, let S := inc (aug L.a t) (aug L.b s) v
    Fibre J (aug φ dummy) S ∧ (2 ≤ (L.possible v).card → S.card = 3)

/-- Incidences with a hub and three spokes, before orientation. -/
def ThreeStars (L : Levels G t E) (φ : E → J.Edge) (s r : V)
    (spoke : Fin 3 → J.Edge) : Prop :=
  let S := inc (Hub.src L.a) (Hub.dst L.b s r t)
  (∀ v, Fibre J (Sum.elim φ spoke) (S v)) ∧
    (∀ v, 2 ≤ (L.possible v).card → (S (some v)).card = 3)

namespace Layout

private theorem sum_marks (φ : E → J.Edge) (T : Finset E) (j : J.Edge) :
    (∑ e ∈ univ.filter (fun e => φ e = j), if e ∈ T then (1 : ℝ) else 0) =
      ∑ e ∈ T, mark (φ e) j := by
  calc
    _ = ∑ e, if e ∈ T then mark (φ e) j else 0 := by
      rw [sum_filter]
      exact sum_congr rfl (fun e _ => by unfold mark; split_ifs <;> grind)
    _ = _ := by rw [← sum_filter]; simp

variable (F : Layout L) (K : Turns L J φ)

/-- The two movable turns induce a family of admissible orientations. -/
def variations : Variations G t J φ (L.At L.top) (L.At L.bottom) where
  C := K.C
  D := K.D
  orient := F.order
  common j := ∑ e ∈ univ.filter (fun e => φ e = j), fixedCount L e
  rule x y j := by
    obtain ⟨a,ha,hc⟩ := K.spare x
    obtain ⟨b,d,hbd,hb,h₁,h₂⟩ := K.pair y
    have h := sum_congr (s₁ := univ.filter (fun e => φ e = j)) rfl
      (fun e _ => F.balance x y e)
    rw [sum_add_distrib,sum_add_distrib,sum_marks,sum_marks,ha,hb,sum_insert
      (show b ∉ ({d} : Finset E) by simp [hbd]),sum_singleton,sum_singleton,hc,h₁,h₂] at h
    unfold Order.count
    rw [add_assoc]
    exact h

theorem two_completion {dummy : J.Edge} (h : TwoStars L φ s dummy) :
    TwoCompletion (F.variations K) s dummy := by
  intro x y v
  change Fibre J _ (inc (aug (F.tail x y) t) (aug (F.head x y) s) v) ∧
    ((exits (F.tail x y) v).card = 2 →
      (inc (aug (F.tail x y) t) (aug (F.head x y) s) v).card = 3)
  have he : inc (aug (F.tail x y) t) (aug (F.head x y) s) v = inc (aug L.a t) (aug L.b s) v := by
    ext e
    rw [inc,inc,mem_filter,mem_filter]
    cases e with
    | none => rfl
    | some e =>
      have := F.edge x y e
      simp only [aug]
      grind
  rw [he]
  exact ⟨(h v).1,fun hc => (h v).2 (hc ▸ card_le_card (F.possible_exit x y v))⟩

theorem three_completion {spoke : Fin 3 → J.Edge} (h : ThreeStars L φ s r spoke) :
    ThreeCompletion (F.variations K) s r spoke := by
  intro x y
  have he : inc (Hub.src (F.tail x y)) (Hub.dst (F.head x y) s r t) =
      inc (Hub.src L.a) (Hub.dst L.b s r t) := by
    funext v
    ext e
    rw [inc,inc,mem_filter,mem_filter]
    cases e with
    | inr e => rfl
    | inl e =>
      have := F.edge x y e
      simp only [Hub.src,Hub.dst,Sum.elim_inl,Function.comp_apply]
      grind
  dsimp only [variations,order]
  rw [he]
  exact ⟨h.1,fun v hc => h.2 v (hc ▸ card_le_card (F.possible_exit x y v))⟩

include F in
theorem two_terminal_strict (h : Primitive J) {dummy : J.Edge} (ha : TwoStars L φ s dummy)
    {M : J.Edge → Prop} (hM : IsPerfectMatching J M) (hC : Mixed K.C M) (hD : Mixed K.D M) :
    ∃ c o, Tour G c ∧ OpenTour G s t o ∧
      length c + 2 * length o ≤ 4 * (Fintype.card V : ℝ) - 6 :=
  Adaptive.two_terminal_strict (A := F.variations K) h (F.two_completion K ha) hM hC hD

include F in
theorem three_terminal_strict (h : Primitive J) {spoke : Fin 3 → J.Edge}
    (ha : ThreeStars L φ s r spoke) (hsr : s ≠ r) (hst : s ≠ t) (hrt : r ≠ t)
    {M : J.Edge → Prop} (hM : IsPerfectMatching J M) (hC : Mixed K.C M) (hD : Mixed K.D M) :
    ∃ x y z, OpenTour G s r x ∧ OpenTour G s t y ∧ OpenTour G r t z ∧
      length x + length y + length z ≤ 4 * (Fintype.card V : ℝ) - 6 :=
  Adaptive.three_terminal_strict (A := F.variations K) h (F.three_completion K ha) hsr hst hrt hM hC hD

include F in
theorem two_terminal_unsubdivided (h : Primitive J) {b : J.Edge} (ha : TwoStars L φ s b)
    (he : Function.Bijective (aug φ b)) (hC : Rim K.C b) (u : L.At L.top) (v : L.At L.bottom)
    (hs : Second b (K.C u).spare) :
    ∃ c o, Tour G c ∧ OpenTour G s t o ∧
      length c + 2 * length o ≤ 4 * (Fintype.card V : ℝ) - 6 :=
  Adaptive.two_terminal_unsubdivided (A := F.variations K) h (F.two_completion K ha) he hC u v hs

end Layout
end
end Gap.Adaptive.Levels
