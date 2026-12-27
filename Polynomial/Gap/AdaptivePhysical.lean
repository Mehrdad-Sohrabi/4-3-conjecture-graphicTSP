import Gap.AdaptiveNetwork

/-! # Lifting the adaptive orientation to every physical chain -/
noncomputable section
namespace Gap.Adaptive.Network
open Finset GraphicTSP GraphicTSP.Matching Labelled Peripheral
open scoped Classical
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {G : SimpleGraph V}
    {J : MGraph} {φ : E → J.Edge} {active : J.Edge → Prop} {z c : ℕ} {b : J.Edge}
    {S T : Finset ℕ} {v t : V} {i : ℕ} {N : Network G J active φ}

structure Ends (N : Network G J active φ) (t : V) (z c : ℕ) : Prop where
  sink : N.base t = some c
  omitted : ∀ f, ¬active f → J.Incident f z
  start : ∀ v, N.base v = some z → (inc N.a N.d v).card = 2

variable {r : ℕ → ℕ}

omit [Fintype V] in
lemma exit_of (h : J.WF) (hv : N.base v = some i) {e} (he : e ∈ inc N.a N.d v)
    (hi : rear r (φ e) = i) : N.tail r e = v := by
  rw [← N.incident_set r] at he
  rcases (mem_filter.mp he).2 with he|he
  · exact he
  have hh := N.to_node r e (show N.base (N.head r e) = some i from he.symm ▸ hv)
  exact ((Obstruction.vertices h (ends_oriented r (φ e))).2.2 (hi.trans hh.symm)).elim

omit [Fintype V] in
lemma image_exits (h : J.WF) (hv : N.base v = some i) :
    (exits (N.tail r) v).card = ((outgoing J r i).filter active).card := by
  obtain ⟨_,_,inj,sur⟩ := N.nodes _ _ hv
  have mem (e) (he : e ∈ exits (N.tail r) v) : e ∈ inc N.a N.d v := by
    rw [← N.incident_set r]
    exact mem_filter.mpr ⟨mem_univ _,Or.inl (mem_filter.mp he).2⟩
  apply card_bij (fun e _ => φ e)
  · intro e he
    have heq := (mem_filter.mp he).2
    exact mem_filter.mpr ⟨mem_out.mpr (N.from_node r e (heq.symm ▸ hv)),N.runs _⟩
  · exact fun e he g hg heq => inj (mem _ he) (mem _ hg) heq
  · intro f hf
    obtain ⟨ho,ha⟩ := mem_filter.mp hf
    have hi := mem_out.mp ho
    obtain ⟨e,he,rfl⟩ := sur (show f ∈ {f | active f ∧ J.Incident f i} from
      ⟨ha,(incident r f i).mpr (.inl hi.symm)⟩)
    exact ⟨e,mem_filter.mpr ⟨mem_univ _,exit_of h hv he hi⟩,rfl⟩

variable (B : Ends N t z c) (A : Zones J b z c S T) (P : Plan J z c S T)
    (x : Meet S z) (y : Fork T c)
include B A

omit [Fintype V] in
lemma original_exits (hv : N.base v = some i) (hn : i ≠ z) :
    (exits (N.tail (P.rank x y)) v).card = (outgoing J (P.rank x y) i).card := by
  rw [image_exits A.kernel.wf hv]
  have hh (f) (hf : f ∈ outgoing J (P.rank x y) i) : active f := by
    by_contra h
    exact hn ((mem_out.mp hf).symm.trans ((P.first_iff x y A f).mpr (B.omitted _ h)))
  rw [filter_true_of_mem hh]

omit [Fintype V] in
lemma start_exits (hv : N.base v = some z) :
    (exits (N.tail (P.rank x y)) v).card = 2 := by
  have he : exits (N.tail (P.rank x y)) v = inc N.a N.d v := by
    ext e
    constructor
    · intro he
      rw [← N.incident_set (P.rank x y)]
      exact mem_filter.mpr ⟨mem_univ _,Or.inl (mem_filter.mp he).2⟩
    · intro he
      have hi := ((N.nodes _ _ hv).2.1 he).2
      exact mem_filter.mpr ⟨mem_univ _,exit_of A.kernel.wf hv he ((P.first_iff x y A _).mpr hi)⟩
  rw [he,B.start _ hv]

omit [Fintype V] in
lemma reserve_eq (hv : N.base v = some i) :
    (exits (N.tail (P.rank x y)) v).card = 1 ↔
      (outgoing J (P.rank x y) i).card = 1 := by
  by_cases he : i = z
  · subst i
    rw [start_exits B A P x y hv,P.first_exits x y A]
    decide
  rw [original_exits B A P x y hv he]

def order : Order G t E where
  a := N.tail (P.rank x y)
  b := N.head (P.rank x y)
  rank := N.rank (P.rank x y) b
  physical := N.physical _
  down := N.decreases _ b (P.down x y A)
  last := by
    apply eq_empty_of_forall_notMem
    intro e he
    have hh := (mem_filter.mp he).2
    exact P.not_last x y A (φ e) (N.from_node _ e (hh.symm ▸ B.sink))
  sizes v hv := by
    cases hn : N.base v with
    | none => exact Or.inl (N.inner_exits _ hn)
    | some i =>
      by_cases he : i = z
      · subst i; exact Or.inr (start_exits B A P x y hn)
      have hi : i ≠ c := fun hh => hv (N.unique v t c (hh ▸ hn) B.sink)
      rw [original_exits B A P x y hn he]
      exact P.sizes x y A (N.nodes _ _ hn).1 he hi

end Gap.Adaptive.Network
