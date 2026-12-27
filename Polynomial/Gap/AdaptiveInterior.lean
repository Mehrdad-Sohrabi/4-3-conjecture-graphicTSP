import Gap.AdaptiveSubdivision

/-! # Accounting for subdivision interiors on a moving path

A reversal can change which label leaves a degree-two path vertex, but
both labels map to the same kernel edge. Summing by the tail vertex
makes the extra contribution independent of either meeting point.
-/
noncomputable section
namespace Gap.Adaptive.Levels.Subdivision
open Finset Labelled GraphicTSP Layout
open scoped Classical
variable {V E X Y : Type} [Fintype V] [Fintype E] [DecidableEq V] {G : SimpleGraph V}
variable {t : V} {L : Levels G t E} {J : MGraph} {φ : E → J.Edge}
variable (F : Subdivision L J φ X Y) (x : X) (y : Y)

def interior (L : Levels G t E) (v : V) := L.height v = L.top ∧ (L.lower v).card = 0

def charge (L : Levels G t E) (φ : E → J.Edge) (j : J.Edge) (v : V) : ℝ :=
  if interior L v ∧ (∃ f ∈ L.across v, φ f = j) then 1 else 0

theorem fixedCount_eq (e : E) :
    let v := F.tail x y e
    fixedCount L e = if L.height v = L.top then 0 else if L.height v = L.bottom then 1
      else if (L.lower v).card = 1 then 1 else 0 := by
  dsimp only [fixedCount]
  rcases lt_trichotomy (L.height (L.b e)) (L.height (L.a e)) with h|h|h
  · simp only [tail,F.lower_rank x y h,h,ite_true]
  · have hp := L.parallel e h.symm
    unfold tail
    split_ifs <;> grind
  · have hl := (F.lower_rank x y h).not_gt
    simp only [tail,h.not_gt,hl,ite_false]

/-- Moving the two points on the two paths has this exact effect
on each label, before any bit outcome or price is specified. -/
theorem balance (e : E) :
    (if (F.order x y).reserve e then (1 : ℝ) else 0) +
      (if e ∈ L.possible (F.fork y) then 1 else 0) =
    (fixedCount L e + (if interior L (F.tail x y e) then 1 else 0)) +
      (if e ∈ L.lower (F.meet x).val then 1 else 0) := by
  rw [F.fixedCount_eq x y,← F.meeting x y,← F.branch x y]
  have hx := (F.meet x).property
  have hy := F.destination y
  have hnt := F.tail_ne x y e
  have hn := L.ne
  change (if decide ((exits (F.tail x y) (F.tail x y e)).card = 1) then (1:ℝ) else 0) + _ = _
  have ex (v) : e ∈ exits (F.tail x y) v ↔ F.tail x y e = v := by simp [exits]
  simp only [ex,decide_eq_true_eq,interior]
  have hact := F.active x
  by_cases ht : L.height (F.tail x y e) = L.top
  · rw [F.source_exits x y ht]
    have := F.first _ ht
    split_ifs <;> grind
  by_cases hb : L.height (F.tail x y e) = L.bottom
  · rw [F.sink_exits x y hb]
    split_ifs <;> grind
  rw [F.fixed x y ht hb]
  split_ifs <;> grind

lemma interior_exit {v : V} (hv : interior L v) :
    ∃ e ∈ L.across v, exits (F.tail x y) v = {e} := by
  have hn : v ≠ (F.meet x).val := by
    intro he
    have hh := hv.2
    rw [he,F.active x] at hh
    contradiction
  have hh := F.source_exits x y hv.1
  rw [hv.2,ite_eq_right hn,zero_add] at hh
  obtain ⟨e,he⟩ := card_eq_one.mp hh
  refine ⟨e,?_,he⟩
  obtain ⟨hi,hle⟩ := mem_filter.mp (F.possible_exit x y v
    (show e ∈ _ from he.symm ▸ mem_singleton_self _))
  refine mem_filter.mpr ⟨hi,hle.eq_or_lt.resolve_right fun hl => ?_⟩
  exact (Nat.ne_of_gt (card_pos.mpr ⟨e,mem_filter.mpr ⟨hi,hl⟩⟩)) hv.2

lemma interior_count (j : J.Edge) :
    (∑ e ∈ univ.filter (fun e => φ e = j), if interior L (F.tail x y e) then (1 : ℝ) else 0) =
      ∑ v, charge L φ j v := by
  rw [sum_filter,← sum_fiberwise univ (F.tail x y)]
  apply sum_congr rfl
  intro v _
  change ∑ e ∈ exits (F.tail x y) v, _ = _
  by_cases hv : interior L v
  · obtain ⟨e,he,hh⟩ := F.interior_exit x y hv
    have heq : F.tail x y e = v := (mem_filter.mp (show e ∈ exits (F.tail x y) v from
      hh.symm ▸ mem_singleton_self _)).2
    have hk : (∃ f ∈ L.across v, φ f = j) ↔ φ e = j := by
      constructor
      · rintro ⟨f,hf,rfl⟩
        exact F.straight _ hv.1 hv.2 _ he _ hf
      · exact fun h => ⟨e,he,h⟩
    rw [hh,sum_singleton,heq]
    simp [charge,hv,hk]
  · simp only [charge,hv,false_and,ite_false]
    exact sum_eq_zero fun e he => by rw [(mem_filter.mp he).2]; simp [hv]

private lemma marks (φ : E → J.Edge) (T : Finset E) (j : J.Edge) :
    (∑ e ∈ univ.filter (fun e => φ e = j), if e ∈ T then (1 : ℝ) else 0) =
      ∑ e ∈ T, mark (φ e) j := by
  calc
    _ = ∑ e, if e ∈ T then mark (φ e) j else 0 := by
      rw [sum_filter]
      exact sum_congr rfl (fun e _ => by unfold mark; split_ifs <;> grind)
    _ = _ := by rw [← sum_filter]; simp

/-- The auxiliary turn used to encode an inactive sink contributes
a constant to both sides of the reservation identity. -/
def bonus (j : J.Edge) : ℝ :=
  if h : ∃ w, F.fork w = t then
    mark (F.D h.choose).left j + mark (F.D h.choose).right j
  else 0

omit [Fintype V] in
lemma turn_eq (j : J.Edge) : mark (F.D y).left j + mark (F.D y).right j =
    (∑ e ∈ L.possible (F.fork y), mark (φ e) j) + F.bonus j := by
  unfold bonus
  split
  · rename_i hh
    have hstat := F.stationary hh.choose hh.choose_spec y
    have ht : F.fork y = t := by
      have hn := F.destination hh.choose
      rw [hh.choose_spec] at hn
      have hno := (hn.resolve_left L.t_bottom).2
      exact ((F.destination y).resolve_left (hno _)).1
    rw [ht,F.last_possible,sum_empty,zero_add,hstat]
  · rename_i hh
    have ha := (F.destination y).resolve_right (fun h => hh ⟨y,h.1⟩)
    obtain ⟨b,d,hbd,hb,h₁,h₂⟩ := F.pair y ha
    rw [hb,sum_insert (show b ∉ ({d} : Finset E) by simp [hbd]),sum_singleton,h₁,h₂,add_zero]

def variations : Variations G t J φ X Y where
  C := F.C
  D := F.D
  orient := F.order
  common j := (∑ e ∈ univ.filter (fun e => φ e = j), fixedCount L e) +
    (∑ v, charge L φ j v) + F.bonus j
  rule x y j := by
    obtain ⟨a,ha,hc⟩ := F.spare x
    have h := sum_congr (s₁ := univ.filter (fun e => φ e = j)) rfl
      (fun e _ => F.balance x y e)
    rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,F.interior_count,marks,marks,
      ha,sum_singleton,hc] at h
    unfold Order.count
    rw [add_assoc,F.turn_eq,← add_assoc,h,add_right_comm]

end Gap.Adaptive.Levels.Subdivision
