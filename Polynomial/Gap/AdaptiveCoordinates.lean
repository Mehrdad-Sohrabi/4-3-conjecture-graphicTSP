import Gap.AdaptiveLayout

/-! # Expanding the induced paths by their ordinary linear coordinates

A path is specified once by consecutive positions and labels. Every
choice of meeting point and branch point is handled by the same construction.
-/

namespace Gap.Adaptive.Levels
open Finset GraphicTSP GraphicTSP.Matching Labelled Terminal
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {G : SimpleGraph V}
variable {s r t : V} {L : Levels G t E} {J : MGraph} {φ : E → J.Edge}

/-- Coordinates for an induced labelled path, including the one-vertex path. -/
structure Line (L : Levels G t E) (k : ℕ) where
  pos : V → ℕ
  last : ℕ
  bounded : ∀ v, L.height v = k → pos v ≤ last
  inj : ∀ v w, L.height v = k → L.height w = k → pos v = pos w → v = w
  step : ∀ v, L.height v = k → ∀ e ∈ L.across v,
    pos (L.other v e) + 1 = pos v ∨ pos v + 1 = pos (L.other v e)
  label : ∀ v, L.height v = k → ∀ i ≤ last, i + 1 = pos v ∨ pos v + 1 = i →
    ∃! e, e ∈ L.across v ∧ pos (L.other v e) = i

namespace Line
variable {k : ℕ} (P : Line L k)

def distance (u v : V) := P.pos v - P.pos u + (P.pos u - P.pos v)

omit [Fintype V] in
theorem near (x : L.At k) (v) (hv : L.height v = k) :
    (L.toward (P.distance x.val) v).card = if v = x.val then 0 else 1 := by
  classical
  by_cases he : v = x.val
  · subst v
    simp [toward,distance]
  rw [ite_eq_right he,card_eq_one]
  have hn : P.pos v ≠ P.pos x.val := mt (P.inj v x.val hv x.property) he
  let i := if P.pos v < P.pos x.val then P.pos v + 1 else P.pos v - 1
  have hi : i ≤ P.last := by
    have := P.bounded x.val x.property
    have := P.bounded v hv
    unfold i
    split <;> omega
  obtain ⟨e,⟨ha,heq⟩,hu⟩ := P.label v hv i hi (by unfold i; split <;> omega)
  refine ⟨e,?_⟩
  ext d
  rw [toward,mem_filter,mem_singleton]
  constructor
  · rintro ⟨hd,hl⟩
    apply hu d
    refine ⟨hd,?_⟩
    have hs := P.step v hv d hd
    unfold distance at hl
    unfold i
    split <;> omega
  · rintro rfl
    refine ⟨ha,?_⟩
    unfold distance
    unfold i at heq
    split at heq <;> omega

def metric (x : L.At k) : L.Metric k x where
  dist := P.distance x.val
  sep v hv e he := by
    have hs := P.step v hv e he
    unfold distance
    omega
  near := P.near x

end Line

/-- Static data for a contracted orientation. Only the vertices outside
the two distinguished paths require a previously fixed outgoing rule. -/
structure Paths (L : Levels G t E) where
  src : Line L L.top
  dst : Line L L.bottom
  last : L.lower t = ∅
  rest : ∀ v, v ≠ t → L.height v ≠ L.top → L.height v ≠ L.bottom →
    (L.lower v).card = 1 ∨ (L.lower v).card = 2

namespace Paths
variable (P : Paths L) (K : Turns L J φ)

def expand : Layout L where
  source := P.src.metric
  sink := P.dst.metric
  first v hv := by
    obtain ⟨e,h,_⟩ := K.spare ⟨v,hv⟩
    exact card_eq_one.mpr ⟨e,h⟩
  finalPair v hv := by
    obtain ⟨e,f,h,h',_⟩ := K.pair ⟨v,hv⟩
    exact card_eq_two.mpr ⟨e,f,h,h'⟩
  last := P.last
  rest := P.rest

/-- Sufficient cycle conditions with no given perfect matching. -/
def Rims (K : Turns L J φ) (b : J.Edge) : Prop :=
  (OddRim K.C b ∧ OddRim K.D b) ∨
  (OddRim K.C b ∧ Rim K.D b ∧ ∃ y, Second b (K.D y).spare) ∨
  (OddRim K.D b ∧ Rim K.C b ∧ ∃ x, Second b (K.C x).spare) ∨
  (Rim K.C b ∧ Rim K.D b ∧ ∃ x y, (K.C x).spare = (K.D y).spare ∧ Second b (K.C x).spare)

theorem saving (h : Primitive J) {b : J.Edge} (hr : Rims K b) :
    Saving ((P.expand K).variations K) := by
  rcases hr with ⟨hc,hd⟩ | ho | ho | ⟨hc,hd,x,y,he,hs⟩
  · obtain ⟨M,hM,hb⟩ := h.avoiding b
    exact saving_of_matching _ h hM (hc.mixed h hM hb) (hd.mixed h hM hb)
  · exact saving_one_odd h (.inl ho)
  · exact saving_one_odd h (.inr ho)
  · exact saving_link h hc hd x y he hs

include P in
theorem two_terminal_strict (h : Primitive J) {b : J.Edge}
    (ha : TwoStars L φ s b) (hr : Rims K b) :
    ∃ c o, Tour G c ∧ OpenTour G s t o ∧
      length c + 2 * length o ≤ 4 * (Fintype.card V : ℝ) - 6 :=
  (P.saving K h hr).two_terminal ((P.expand K).two_completion K ha)

include P in
theorem three_terminal_strict (h : Primitive J) {spoke : Fin 3 → J.Edge}
    (ha : ThreeStars L φ s r spoke) (hsr : s ≠ r) (hst : s ≠ t) (hrt : r ≠ t)
    (hr : Rims K (spoke 2)) :
    ∃ x y z, OpenTour G s r x ∧ OpenTour G s t y ∧ OpenTour G r t z ∧
      length x + length y + length z ≤ 4 * (Fintype.card V : ℝ) - 6 :=
  (P.saving K h hr).three_terminal ((P.expand K).three_completion K ha) hsr hst hrt

end Paths
end
end Gap.Adaptive.Levels
