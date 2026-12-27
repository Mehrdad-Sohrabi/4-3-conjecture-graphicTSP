import Gap.AdaptiveMinimal

/-! # A kernel orientation whose source and sink are prescribed -/
noncomputable section
namespace Gap.Adaptive.Flexible
open Finset GraphicTSP GraphicTSP.Matching Labelled Peripheral Terminal Network
open scoped Classical
variable {V E X Y : Type} [Fintype V] [Fintype E] [DecidableEq V] {G : SimpleGraph V}
    {J : MGraph} {φ : E → J.Edge} {active : J.Edge → Prop} {z c : ℕ} {b : J.Edge}
    {v t s r : V} {i : ℕ} {N : Network G J active φ}

structure Regular (J : MGraph) : Prop where
  wf : J.WF
  cubic : J.IsCubic

lemma Regular.of3 (h : Cubic3 J) : Regular J := ⟨h.wf,h.cubic⟩

structure Placement (J : MGraph) (z c : ℕ) where
  rank : ℕ → ℕ
  down : ∀ f : J.Edge, rank (front rank f) < rank (rear rank f)
  high : ∀ f : J.Edge, rear rank f = z ↔ J.Incident f z
  low : ∀ f : J.Edge, rear rank f ≠ c
  interior : ∀ v ∈ J.verts, v ≠ z → v ≠ c →
    (outgoing J rank v).card = 1 ∨ (outgoing J rank v).card = 2

lemma Placement.start_card (R : Placement J z c) (H : Regular J) (hz : z ∈ J.verts) :
    (outgoing J R.rank z).card = 3 := by
  have eq : outgoing J R.rank z = Peripheral.star J z := by
    ext f;rw [mem_out,mem_star,R.high f]
  rw [eq]
  exact H.cubic _ hz

variable (B : Ends N t z c) (H : Regular J) (hz : z ∈ J.verts) (R : Placement J z c)
include B H

omit [Fintype V] in
lemma original_exits (hv : N.base v = some i) (hn : i ≠ z) :
    (exits (N.tail (R.rank)) v).card = (outgoing J (R.rank) i).card := by
  rw [image_exits H.wf hv]
  have hh (f) (hf : f ∈ outgoing J (R.rank) i) : active f := by
    by_contra h
    exact hn ((mem_out.mp hf).symm.trans ((R.high f).mpr (B.omitted _ h)))
  rw [filter_true_of_mem hh]

omit [Fintype V] in
lemma start_exits (hv : N.base v = some z) :
    (exits (N.tail (R.rank)) v).card = 2 := by
  have he : exits (N.tail (R.rank)) v = inc N.a N.d v := by
    ext e
    constructor
    · intro he
      rw [← N.incident_set (R.rank)]
      exact mem_filter.mpr ⟨mem_univ _,Or.inl (mem_filter.mp he).2⟩
    · intro he
      have hi := ((N.nodes _ _ hv).2.1 he).2
      exact mem_filter.mpr ⟨mem_univ _,exit_of H.wf hv he ((R.high _).mpr hi)⟩
  rw [he,B.start _ hv]

include hz in
omit [Fintype V] in
lemma reserve_eq (hv : N.base v = some i) :
    (exits (N.tail (R.rank)) v).card = 1 ↔
      (outgoing J (R.rank) i).card = 1 := by
  by_cases he : i = z
  · subst i
    rw [start_exits B H R hv,R.start_card H hz]
    decide
  rw [original_exits B H R hv he]

def order (b : J.Edge) : Order G t E where
  a := N.tail (R.rank)
  b := N.head (R.rank)
  rank := N.rank (R.rank) b
  physical := N.physical _
  down := N.decreases _ b (R.down)
  last := by
    apply eq_empty_of_forall_notMem
    intro e he
    have hh := (mem_filter.mp he).2
    exact R.low (φ e) (N.from_node _ e (hh.symm ▸ B.sink))
  sizes v hv := by
    cases hn : N.base v with
    | none => exact Or.inl (N.inner_exits _ hn)
    | some i =>
      by_cases he : i = z
      · subst i; exact Or.inr (start_exits B H R hn)
      have hi : i ≠ c := fun hh => hv (N.unique v t c (hh ▸ hn) B.sink)
      rw [original_exits B H R hn he]
      exact R.interior i (N.nodes _ _ hn).1 he hi

include hz in
lemma count (f : J.Edge) : (order B H R b).count φ f =
    fixedCharge active φ f + reserved (R.rank) f := by
  let r := R.rank
  let F := univ.filter (fun e => φ e = f)
  unfold Order.count fixedCharge
  by_cases hf : active f
  · obtain ⟨e,he,hv,hi⟩ := N.unique_start r H.wf f hf
    have he' : e ∈ F := mem_filter.mpr ⟨mem_univ _,he⟩
    have hh (g) (hg : g ∈ F.erase e) :
        (if (order B H R b).reserve g then (1 : ℝ) else 0) = 1 := by
      obtain ⟨hne,hm⟩ := mem_erase.mp hg
      have hn := N.inner_exits r (hi g (mem_filter.mp hm).2 hne)
      change (if decide ((exits (N.tail r) (N.tail r g)).card = 1) then (1 : ℝ) else 0) = _
      rw [hn]
      simp
    have hu : (if (order B H R b).reserve e then (1 : ℝ) else 0) = reserved r f := by
      change (if decide ((exits (N.tail r) (N.tail r e)).card = 1) then (1 : ℝ) else 0) = _
      have h := reserve_eq B H hz R hv
      simp only [decide_eq_true_eq,r,h,reserved]
    rw [ite_eq_left hf,← add_sum_erase _ _ he',sum_congr rfl hh,sum_const,nsmul_eq_mul,mul_one,
      card_erase_of_mem he',Nat.cast_sub (card_pos.mpr ⟨e,he'⟩),Nat.cast_one,hu]
    exact add_comm _ _
  · have hez := (R.high f).mpr (B.omitted f hf)
    have he : F = ∅ := by
      apply eq_empty_of_forall_notMem
      intro e he
      exact hf ((mem_filter.mp he).2 ▸ N.runs e)
    unfold F at he
    rw [he,sum_empty,card_empty,ite_eq_right hf,reserved,hez,R.start_card H hz]
    norm_num

structure Family (J : MGraph) (z c : ℕ) (X Y : Type) where
  C : X → Turn J
  D : Y → Turn J
  place : X → Y → Placement J z c
  baseline : J.Edge → ℝ
  rule : ∀ x y f, reserved (place x y).rank f + mark (D y).left f + mark (D y).right f =
    baseline f + mark (C x).spare f

variable (F : Family J z c X Y)

def adapt (b : J.Edge) (hz : z ∈ J.verts) : Variations G t J φ X Y where
  C := F.C
  D := F.D
  orient x y := order B H (F.place x y) b
  common f := fixedCharge active φ f + F.baseline f
  rule x y f := by
    rw [count B H hz]
    linarith [F.rule x y f]

end Gap.Adaptive.Flexible
