import Gap.AdaptiveLevels

/-! # The orientations at each choice of meeting and branching points

The meeting point has only the spare going out. At the branching point
both path directions go out. These are the only vertices on the two
paths whose exit counts differ from their neighbors' counts.
-/

namespace Gap.Adaptive.Levels.Layout
open Finset Labelled GraphicTSP
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {G : SimpleGraph V}
variable {t : V} {L : Levels G t E}
variable (F : Layout L) (x : L.At L.top) (y : L.At L.bottom)

theorem source_exits {v : V} (hv : L.height v = L.top) :
    (exits (F.tail x y) v).card = if v = x.val then 1 else 2 := by
  classical
  have he : exits (F.tail x y) v = L.lower v ∪ L.toward (F.source x).dist v := by
    ext e
    rw [mem_union]
    constructor
    · intro h
      obtain ⟨hi,hle⟩ := mem_filter.mp (F.possible_exit x y _ h)
      rcases hle.eq_or_lt with he|hl
      · have hr := ((F.mem x y _ _).mp h).2
        have hd := (F.top_rank x y hv (he.trans hv)).mp hr
        exact .inr (mem_filter.mpr ⟨mem_filter.mpr ⟨hi,he⟩,hd⟩)
      · exact .inl (mem_filter.mpr ⟨hi,hl⟩)
    · rintro (he|he)
      · exact F.fixed_exit x y v he
      obtain ⟨he,hlt⟩ := mem_filter.mp he
      obtain ⟨hi,heq⟩ := mem_filter.mp he
      exact (F.mem x y _ _).mpr ⟨hi,(F.top_rank x y hv (heq.trans hv)).mpr hlt⟩
  have hd : Disjoint (L.lower v) (L.toward (F.source x).dist v) := by
    apply disjoint_left.mpr
    intro e h₁ h₂
    exact (mem_filter.mp h₁).2.ne (mem_filter.mp (mem_filter.mp h₂).1).2
  rw [he,card_union_of_disjoint hd,F.first _ hv,(F.source x).near _ hv]
  split <;> rfl

theorem sink_exits {v : V} (hv : L.height v = L.bottom) :
    (exits (F.tail x y) v).card = if v = y.val then 2 else 1 := by
  classical
  have he : L.possible v = exits (F.tail x y) v ∪ L.toward (F.sink y).dist v := by
    ext e
    rw [mem_union]
    constructor
    · intro h
      obtain ⟨hi,hle⟩ := mem_filter.mp h
      rcases hle.eq_or_lt with he|hl
      · have ha : e ∈ L.across v := mem_filter.mpr ⟨hi,he⟩
        rcases lt_or_gt_of_ne ((F.sink y).sep v hv e ha) with hlt|hlt
        · exact .inr (mem_filter.mpr ⟨ha,hlt⟩)
        · exact .inl ((F.mem x y _ _).mpr ⟨hi,(F.bottom_rank x y hv (he.trans hv)).mpr hlt⟩)
      · exact .inl (F.fixed_exit x y _ (mem_filter.mpr ⟨hi,hl⟩))
    · rintro (he|he)
      · exact F.possible_exit x y v he
      obtain ⟨hi,heq⟩ := mem_filter.mp (mem_filter.mp he).1
      exact mem_filter.mpr ⟨hi,heq.le⟩
  have hd : Disjoint (exits (F.tail x y) v) (L.toward (F.sink y).dist v) := by
    apply disjoint_left.mpr
    intro e h₁ h₂
    obtain ⟨ha,hl⟩ := mem_filter.mp h₂
    have h := ((F.mem x y _ _).mp h₁).2
    exact hl.asymm ((F.bottom_rank x y hv ((mem_filter.mp ha).2.trans hv)).mp h)
  have h := F.finalPair _ hv
  rw [he,card_union_of_disjoint hd,(F.sink y).near _ hv] at h
  split_ifs at * <;> omega

def order : Order G t E where
  a := F.tail x y
  b := F.head x y
  rank := F.rank x y
  physical e := by
    rcases F.edge x y e with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · rw [h₁,h₂]; exact L.adj e
    · rw [h₁,h₂]; exact (L.adj e).symm
  down := F.down x y
  last := (F.fixed x y L.t_top L.t_bottom).trans F.last
  sizes v ht := by
    by_cases h₁ : L.height v = L.top
    · rw [F.source_exits x y h₁]; split <;> simp
    by_cases h₂ : L.height v = L.bottom
    · rw [F.sink_exits x y h₂]; split <;> simp
    rw [F.fixed x y h₁ h₂]
    exact F.rest v ht h₁ h₂

theorem meeting : exits (F.tail x y) x.val = L.lower x.val := by
  apply (eq_of_subset_of_card_le (F.fixed_exit x y x.val) _).symm
  rw [F.source_exits x y x.property,F.first _ x.property,ite_eq_left rfl]

theorem branch : exits (F.tail x y) y.val = L.possible y.val := by
  apply eq_of_subset_of_card_le (F.possible_exit x y y.val)
  rw [F.sink_exits x y y.property,F.finalPair _ y.property,ite_eq_left rfl]

/-- The fixed contribution counts the sink path labels and those labels
at other levels which are reserved in the contracted orientation. -/
def fixedCount (L : Levels G t E) (e : E) : ℝ :=
  let v := if L.height (L.b e) < L.height (L.a e) then L.a e else L.b e
  if L.height v = L.top then 0 else if L.height v = L.bottom then 1
  else if (L.lower v).card = 1 then 1 else 0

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
      (if e ∈ L.possible y.val then 1 else 0) =
    fixedCount L e + (if e ∈ L.lower x.val then 1 else 0) := by
  rw [F.fixedCount_eq x y,← F.meeting x y,← F.branch x y]
  have hx := x.property
  have hy := y.property
  have hn := L.ne
  change (if decide ((exits (F.tail x y) (F.tail x y e)).card = 1) then (1:ℝ) else 0) + _ = _
  have ex (v) : e ∈ exits (F.tail x y) v ↔ F.tail x y e = v := by simp [exits]
  simp only [ex,decide_eq_true_eq]
  by_cases ht : L.height (F.tail x y e) = L.top
  · rw [F.source_exits x y ht]
    split_ifs <;> grind
  by_cases hb : L.height (F.tail x y e) = L.bottom
  · rw [F.sink_exits x y hb]
    split_ifs <;> grind
  rw [F.fixed x y ht hb]
  split_ifs <;> grind

end
end Gap.Adaptive.Levels.Layout
