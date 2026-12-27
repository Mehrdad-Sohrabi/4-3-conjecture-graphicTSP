import Gap.AdaptivePrimitive

/-! # Orienting paths with degree-two subdivision vertices

Use the original linear coordinates, now allowing zero lower labels on the
source path. Only vertices with a spare may be chosen as meeting points.
Only vertices with two different kernel labels may serve as branch points.
-/
noncomputable section
namespace Gap.Adaptive.Levels
open Finset Labelled GraphicTSP
open scoped Classical
variable {V E X Y : Type} [Fintype V] [Fintype E] [DecidableEq V] {G : SimpleGraph V}
variable {t : V} {L : Levels G t E} {J : MGraph} {φ : E → J.Edge}

/-- The two distinguished physical paths may have subdivisions. The
coordinates refer to physical vertices. Only the chosen sets of genuine
kernel turns will be used to vary the orientation. -/
structure Subdivision (L : Levels G t E) (J : MGraph) (φ : E → J.Edge) (X Y : Type)
    extends Paths L where
  C : X → Turn J
  D : Y → Turn J
  meet : X → L.At L.top
  fork : Y → V
  /-- A stationary sink is represented by t and an empty bottom level. -/
  destination : ∀ y, L.height (fork y) = L.bottom ∨
    (fork y = t ∧ ∀ v, L.height v ≠ L.bottom)
  stationary : ∀ y, fork y = t → ∀ w, D w = D y
  first : ∀ v, L.height v = L.top → (L.lower v).card ≤ 1
  straight : ∀ v, L.height v = L.top → (L.lower v).card = 0 →
    ∀ e ∈ L.across v, ∀ f ∈ L.across v, φ e = φ f
  finalPair : ∀ v, L.height v = L.bottom → (L.possible v).card = 2
  spare : ∀ x, ∃ e, L.lower (meet x).val = {e} ∧ φ e = (C x).spare
  pair : ∀ y, L.height (fork y) = L.bottom → ∃ e d, e ≠ d ∧ L.possible (fork y) = {e,d} ∧
    φ e = (D y).left ∧ φ d = (D y).right

namespace Subdivision
variable (F : Subdivision L J φ X Y) (x : X) (y : Y)
def source := F.src.metric (F.meet x)
def sink := F.dst.distance (F.fork y)

omit [Fintype V] in
lemma at_sink {v} (hv : L.height v = L.bottom) : L.height (F.fork y) = L.bottom :=
  (F.destination y).resolve_right (fun h => h.2 v hv)

omit [Fintype V] in
lemma sink_sep (v) (hv : L.height v = L.bottom) (e) (he : e ∈ L.across v) :
    F.sink y (L.other v e) ≠ F.sink y v :=
  (F.dst.metric ⟨F.fork y,F.at_sink y hv⟩).sep v hv e he

omit [Fintype V] in
lemma sink_near (v) (hv : L.height v = L.bottom) :
    (L.toward (F.sink y) v).card = if v = F.fork y then 0 else 1 :=
  (F.dst.metric ⟨F.fork y,F.at_sink y hv⟩).near v hv

omit [Fintype V] in
lemma active : (L.lower (F.meet x).val).card = 1 := by
  obtain ⟨e,he,_⟩ := F.spare x
  rw [he,card_singleton]

/-- Spacing between consecutive heights, large enough for either path. -/
def gap : ℕ := 1 + ∑ v, ((F.source x).dist v + (F.sink y) v)

def offset (v : V) : ℕ :=
  if L.height v = L.top then (F.source x).dist v
  else if L.height v = L.bottom then F.gap x y - 1 - (F.sink y) v
  else 0

def rank (v : V) : ℕ := F.gap x y * L.height v + F.offset x y v

theorem bound (v : V) :
    (F.source x).dist v + (F.sink y) v < F.gap x y := by
  have h := single_le_sum (s := univ) (f := fun u => (F.source x).dist u + (F.sink y) u)
    (fun _ _ => Nat.zero_le _) (mem_univ v)
  unfold gap
  omega

theorem lower_rank {v w : V} (hv : L.height w < L.height v) :
    F.rank x y w < F.rank x y v := by
  have h := Nat.mul_le_mul_left (F.gap x y) (show L.height w + 1 ≤ L.height v by omega)
  rw [Nat.mul_add,Nat.mul_one] at h
  have hw : F.offset x y w < F.gap x y := by
    have := F.bound x y w
    unfold offset
    split_ifs <;> omega
  unfold rank
  omega

theorem top_rank {v w : V} (hv : L.height v = L.top) (hw : L.height w = L.top) :
    F.rank x y w < F.rank x y v ↔ (F.source x).dist w < (F.source x).dist v := by
  simp [rank,offset,hv,hw]

theorem bottom_rank {v w : V} (hv : L.height v = L.bottom) (hw : L.height w = L.bottom) :
    F.rank x y w < F.rank x y v ↔ (F.sink y) v < (F.sink y) w := by
  have hv' := F.bound x y v
  have hw' := F.bound x y w
  simp only [rank,offset,hv,hw,ite_eq_right L.ne.symm,ite_true]
  omega

theorem distinct (e : E) : F.rank x y (L.a e) ≠ F.rank x y (L.b e) := by
  rcases lt_trichotomy (L.height (L.a e)) (L.height (L.b e)) with hl|hl|hl
  · exact (F.lower_rank x y hl).ne
  · have ha : e ∈ L.across (L.a e) := by simp [across,other,inc,hl]
    have ho : L.other (L.a e) e = L.b e := by simp [other]
    rcases L.parallel e hl with h|h
    · have he := (F.source x).sep _ h _ ha
      rw [ho] at he
      rcases lt_or_gt_of_ne he with he|he
      · exact ((F.top_rank x y h (hl.symm.trans h)).mpr he).ne.symm
      · exact ((F.top_rank x y (hl.symm.trans h) h).mpr he).ne
    · have he := F.sink_sep y _ h _ ha
      rw [ho] at he
      rcases lt_or_gt_of_ne he with he|he
      · exact ((F.bottom_rank x y (hl.symm.trans h) h).mpr he).ne
      · exact ((F.bottom_rank x y h (hl.symm.trans h)).mpr he).ne.symm
  · exact (F.lower_rank x y hl).ne.symm

def tail (e : E) : V := if F.rank x y (L.b e) < F.rank x y (L.a e) then L.a e else L.b e
def head (e : E) : V := if F.rank x y (L.b e) < F.rank x y (L.a e) then L.b e else L.a e

theorem edge (e : E) :
    (F.tail x y e = L.a e ∧ F.head x y e = L.b e) ∨
    (F.tail x y e = L.b e ∧ F.head x y e = L.a e) := by
  unfold tail head
  split <;> simp

theorem down (e : E) : F.rank x y (F.head x y e) < F.rank x y (F.tail x y e) := by
  have := F.distinct x y e
  unfold tail head
  split <;> omega

theorem mem (e : E) (v : V) : e ∈ exits (F.tail x y) v ↔
    e ∈ inc L.a L.b v ∧ F.rank x y (L.other v e) < F.rank x y v := by
  have h := F.edge x y e
  have hn := (L.adj e).ne
  have hd := F.down x y e
  simp only [exits,inc,mem_filter,mem_univ,true_and,other]
  split <;> grind

theorem possible_exit (v : V) : exits (F.tail x y) v ⊆ L.possible v := by
  intro e he
  obtain ⟨hi,hl⟩ := (F.mem x y _ _).mp he
  exact mem_filter.mpr ⟨hi,le_of_not_gt (fun h => hl.asymm (F.lower_rank x y h))⟩

theorem fixed_exit (v : V) : L.lower v ⊆ exits (F.tail x y) v := by
  intro e he
  obtain ⟨hi,hl⟩ := mem_filter.mp he
  exact (F.mem x y _ _).mpr ⟨hi,F.lower_rank x y hl⟩

theorem fixed {v : V} (ht : L.height v ≠ L.top) (hb : L.height v ≠ L.bottom) :
    exits (F.tail x y) v = L.lower v := by
  refine Subset.antisymm ?_ (F.fixed_exit x y v)
  intro e he
  obtain ⟨hi,hl⟩ := mem_filter.mp (F.possible_exit x y v he)
  refine mem_filter.mpr ⟨hi,lt_of_le_of_ne hl ?_⟩
  intro heq
  have hn := L.parallel e
  simp only [inc,mem_filter,mem_univ,true_and] at hi
  unfold other at heq
  split at heq <;> grind

theorem source_exits {v : V} (hv : L.height v = L.top) :
    (exits (F.tail x y) v).card = (L.lower v).card + if v = (F.meet x).val then 0 else 1 := by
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
  rw [he,card_union_of_disjoint hd,(F.source x).near _ hv]

theorem sink_exits {v : V} (hv : L.height v = L.bottom) :
    (exits (F.tail x y) v).card = if v = (F.fork y) then 2 else 1 := by
  classical
  have he : L.possible v = exits (F.tail x y) v ∪ L.toward (F.sink y) v := by
    ext e
    rw [mem_union]
    constructor
    · intro h
      obtain ⟨hi,hle⟩ := mem_filter.mp h
      rcases hle.eq_or_lt with he|hl
      · have ha : e ∈ L.across v := mem_filter.mpr ⟨hi,he⟩
        rcases lt_or_gt_of_ne (F.sink_sep y v hv e ha) with hlt|hlt
        · exact .inr (mem_filter.mpr ⟨ha,hlt⟩)
        · exact .inl ((F.mem x y _ _).mpr ⟨hi,(F.bottom_rank x y hv (he.trans hv)).mpr hlt⟩)
      · exact .inl (F.fixed_exit x y _ (mem_filter.mpr ⟨hi,hl⟩))
    · rintro (he|he)
      · exact F.possible_exit x y v he
      obtain ⟨hi,heq⟩ := mem_filter.mp (mem_filter.mp he).1
      exact mem_filter.mpr ⟨hi,heq.le⟩
  have hd : Disjoint (exits (F.tail x y) v) (L.toward (F.sink y) v) := by
    apply disjoint_left.mpr
    intro e h₁ h₂
    obtain ⟨ha,hl⟩ := mem_filter.mp h₂
    have h := ((F.mem x y _ _).mp h₁).2
    exact hl.asymm ((F.bottom_rank x y hv ((mem_filter.mp ha).2.trans hv)).mp h)
  have h := F.finalPair _ hv
  rw [he,card_union_of_disjoint hd,F.sink_near y _ hv] at h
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
    · rw [F.source_exits x y h₁]
      split
      · subst v
        simp [F.active x]
      · have := F.first v h₁
        omega
    by_cases h₂ : L.height v = L.bottom
    · rw [F.sink_exits x y h₂]; split <;> simp
    rw [F.fixed x y h₁ h₂]
    exact F.rest v ht h₁ h₂

theorem meeting : exits (F.tail x y) (F.meet x).val = L.lower (F.meet x).val := by
  apply (eq_of_subset_of_card_le (F.fixed_exit x y (F.meet x).val) _).symm
  rw [F.source_exits x y (F.meet x).property,ite_eq_left rfl,add_zero]

include F in
omit [Fintype V] in
lemma last_possible : L.possible t = ∅ := by
  apply eq_empty_of_forall_notMem
  intro e he
  obtain ⟨hi,hle⟩ := mem_filter.mp he
  have hn : L.height (L.other t e) ≠ L.height t := by
    have hp := L.parallel e
    have h₁ := L.t_top
    have h₂ := L.t_bottom
    simp only [inc,mem_filter,mem_univ,true_and] at hi
    unfold other
    split <;> grind
  have hm : e ∈ L.lower t := mem_filter.mpr ⟨hi,lt_of_le_of_ne hle hn⟩
  exact notMem_empty _ (F.last ▸ hm)

theorem branch : exits (F.tail x y) (F.fork y) = L.possible (F.fork y) := by
  rcases F.destination y with hb|⟨hf,_⟩
  · apply eq_of_subset_of_card_le (F.possible_exit x y (F.fork y))
    rw [F.sink_exits x y hb,F.finalPair _ hb,ite_eq_left rfl]
  · rw [hf,F.last_possible,F.fixed x y L.t_top L.t_bottom,F.last]

theorem tail_ne (e) : F.tail x y e ≠ t := by
  intro he
  have hm : e ∈ exits (F.tail x y) t := mem_filter.mpr ⟨mem_univ _,he⟩
  rw [F.fixed x y L.t_top L.t_bottom,F.last] at hm
  exact notMem_empty _ hm

end Subdivision
end Gap.Adaptive.Levels
