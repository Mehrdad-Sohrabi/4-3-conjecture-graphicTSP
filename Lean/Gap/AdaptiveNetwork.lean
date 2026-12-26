import Gap.AdaptiveKernelRule

/-! # A subdivision of a prescribed set of kernel labels

The data are independent of every adaptive choice. Original vertices
have a kernel index, whereas chain interiors have one incoming and one
outgoing label over the same kernel edge. Position increases along
the reference direction. No lower bound on the chain length beyond
one physical edge is used.
-/
noncomputable section
namespace Gap.Adaptive
open Finset GraphicTSP GraphicTSP.Matching Labelled Peripheral
open scoped Classical
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {G : SimpleGraph V}
    {J : MGraph} {φ : E → J.Edge} {active : J.Edge → Prop} {z c : ℕ} {b : J.Edge}
    {S T : Finset ℕ} {v : V} {i : ℕ}

structure Network (G : SimpleGraph V) (J : MGraph) (active : J.Edge → Prop)
    (φ : E → J.Edge) where
  a : E → V
  d : E → V
  adj : ∀ e, G.Adj (a e) (d e)
  base : V → Option ℕ
  unique : ∀ u v i, base u = some i → base v = some i → u = v
  full : ∀ f, active f → ∀ i, J.Incident f i → ∃ v, base v = some i
  nodes : ∀ v i, base v = some i → i ∈ J.verts ∧
    Set.BijOn φ (↑(inc a d v)) {f | active f ∧ J.Incident f i}
  runs : ∀ e, active (φ e)
  first : ∀ e i, base (a e) = some i → (J.ends (φ e)).1 = i
  last : ∀ e i, base (d e) = some i → (J.ends (φ e)).2 = i
  inner : ∀ v, base v = none → ∃ e g, a e = v ∧ d g = v ∧ φ e = φ g ∧ inc a d v = {e,g}
  pos : V → ℕ
  increasing : ∀ e, base (a e) = none → base (d e) = none → pos (a e) < pos (d e)

namespace Network
variable (N : Network G J active φ) (r : ℕ → ℕ)

def forward (f : J.Edge) : Prop := r (J.ends f).2 < r (J.ends f).1
def tail (e : E) := if forward r (φ e) then N.a e else N.d e
def head (e : E) := if forward r (φ e) then N.d e else N.a e

omit [Fintype V] in
lemma edge (e) : (N.tail r e = N.a e ∧ N.head r e = N.d e) ∨
    (N.tail r e = N.d e ∧ N.head r e = N.a e) := by
  unfold tail head
  split <;> simp

omit [Fintype V] in
lemma physical (e) : G.Adj (N.tail r e) (N.head r e) := by
  rcases N.edge r e with ⟨h,h'⟩|⟨h,h'⟩
  · rw [h,h']; exact N.adj _
  · rw [h,h']; exact (N.adj _).symm

omit [Fintype V] in
lemma incident_set (v) : inc (N.tail r) (N.head r) v = inc N.a N.d v := by
  ext e
  have := N.edge r e
  simp only [inc,mem_filter,mem_univ,true_and]
  grind

omit [Fintype V] in
lemma from_node (e) (h : N.base (N.tail r e) = some i) : rear r (φ e) = i := by
  simp only [tail,forward] at h
  unfold rear
  by_cases hh : r (J.ends (φ e)).2 < r (J.ends (φ e)).1
  · simp only [hh,ite_true] at h ⊢; exact N.first _ _ h
  · simp only [hh,ite_false] at h ⊢; exact N.last _ _ h

omit [Fintype V] in
lemma to_node (e) (h : N.base (N.head r e) = some i) : front r (φ e) = i := by
  simp only [head,forward] at h
  unfold front
  by_cases hh : r (J.ends (φ e)).2 < r (J.ends (φ e)).1
  · simp only [hh,ite_true] at h ⊢; exact N.last _ _ h
  · simp only [hh,ite_false] at h ⊢; exact N.first _ _ h

omit [Fintype V] in
lemma inner_pair (hv : N.base v = none) :
    ∃ e g, e ≠ g ∧ N.tail r e = v ∧ N.head r g = v ∧ φ e = φ g ∧ inc N.a N.d v = {e,g} := by
  obtain ⟨e,g,ha,hd,he,hi⟩ := N.inner v hv
  have hn : e ≠ g := by rintro rfl; exact (N.adj _).ne (ha.trans hd.symm)
  by_cases hf : forward r (φ g)
  · exact ⟨e,g,hn,by simp [tail,he,hf,ha],by simp [head,hf,hd],he,hi⟩
  · exact ⟨g,e,hn.symm,by simp [tail,hf,hd],by simp [head,he,hf,ha],he.symm,
      hi.trans (pair_comm _ _)⟩

omit [Fintype V] in
lemma inner_exits (hv : N.base v = none) : (exits (N.tail r) v).card = 1 := by
  obtain ⟨e,g,hn,he,hg,_,hi⟩ := N.inner_pair r hv
  apply card_eq_one.mpr
  refine ⟨e,?_⟩
  ext f
  simp only [exits,mem_filter,mem_univ,true_and,mem_singleton]
  refine ⟨fun h => ?_,fun hh => hh.symm ▸ he⟩
  have hm : f ∈ inc N.a N.d v := by
    rw [← N.incident_set r]
    exact mem_filter.mpr ⟨mem_univ _,Or.inl h⟩
  rw [hi,mem_insert,mem_singleton] at hm
  exact hm.resolve_right (fun h' => (N.physical r g).ne ((show N.tail r g = v from h' ▸ h).trans hg.symm))

omit [Fintype V] in
lemma inner_fibre (hv : N.base v = none) : Fibre J φ (inc N.a N.d v) := by
  obtain ⟨e,g,hn,_,_,he,hi⟩ := N.inner_pair (fun _ => 0) hv
  rw [hi]
  refine Or.inl ⟨card_pair hn,?_⟩
  simp only [mem_insert,mem_singleton]
  grind

def scale := 2 + ∑ v, N.pos v

lemma bound (v) : N.pos v + 2 ≤ N.scale := by
  have := single_le_sum (s := univ) (f := N.pos) (fun _ _ => Nat.zero_le _) (mem_univ v)
  unfold scale
  omega

def wire (b : J.Edge) (v : V) : J.Edge :=
  if h : N.base v = none then φ (N.inner v h).choose else b

omit [Fintype V] in
lemma wire_eq (b : J.Edge) (hv : N.base v = none) {e : E} (he : e ∈ inc N.a N.d v) :
    N.wire b v = φ e := by
  unfold wire
  rw [dite_eq_left hv]
  obtain ⟨g,_,_,hφ,hi⟩ := (N.inner v hv).choose_spec
  rw [hi,mem_insert,mem_singleton] at he
  grind

def offset (v) (f : J.Edge) :=
  if forward r f then N.scale - 1 - N.pos v else N.pos v + 1

lemma offset_range (v) (f : J.Edge) : 0 < N.offset r v f ∧ N.offset r v f < N.scale := by
  have := N.bound v
  unfold offset
  split <;> omega

def rank (b : J.Edge) (v) :=
  match N.base v with
  | some i => N.scale * r i
  | none => N.scale * r (front r (N.wire b v)) + N.offset r v (N.wire b v)

lemma rank_inner (b : J.Edge) (hv : N.base v = none) {e : E} (he : e ∈ inc N.a N.d v) :
    N.rank r b v = N.scale * r (front r (φ e)) + N.offset r v (φ e) := by
  simp [rank,hv,N.wire_eq b hv he]

lemma decreases (b : J.Edge) (h : ∀ f : J.Edge, r (front r f) < r (rear r f)) (e : E) :
    N.rank r b (N.head r e) < N.rank r b (N.tail r e) := by
  have hh : e ∈ inc N.a N.d (N.head r e) := by
    rw [← N.incident_set r]; exact mem_filter.mpr ⟨mem_univ _,Or.inr rfl⟩
  have ht : e ∈ inc N.a N.d (N.tail r e) := by
    rw [← N.incident_set r]; exact mem_filter.mpr ⟨mem_univ _,Or.inl rfl⟩
  have hl := Nat.mul_le_mul_left N.scale (show r (front r (φ e)) + 1 ≤ r (rear r (φ e)) from h _)
  rw [Nat.mul_add,Nat.mul_one] at hl
  have hb := N.offset_range r (N.head r e) (φ e)
  have hb' := N.offset_range r (N.tail r e) (φ e)
  cases hn : N.base (N.head r e) with
  | none =>
    rw [N.rank_inner r b hn hh]
    cases hm : N.base (N.tail r e) with
    | none =>
      rw [N.rank_inner r b hm ht]
      apply Nat.add_lt_add_left
      have h₁ := N.bound (N.a e)
      have h₂ := N.bound (N.d e)
      by_cases hf : forward r (φ e)
      · simp only [head,tail,offset,hf,ite_true] at hm hn ⊢
        have := N.increasing _ hm hn
        omega
      · simp only [head,tail,offset,hf,ite_false] at hm hn ⊢
        exact Nat.add_lt_add_right (N.increasing _ hn hm) _
    | some i =>
      have hi := N.from_node r e hm
      simp only [rank,hm] at *
      rw [hi] at hl
      exact lt_of_lt_of_le (Nat.add_lt_add_left hb.2 _) hl
  | some j =>
    have hj := N.to_node r e hn
    cases hm : N.base (N.tail r e) with
    | none =>
      rw [N.rank_inner r b hm ht]
      simp only [rank,hn,hj]
      exact Nat.lt_add_of_pos_right hb'.1
    | some i =>
      have hi := N.from_node r e hm
      have hk := N.bound (N.head r e)
      simp only [rank,hn,hm]
      rw [hi,hj] at hl
      exact lt_of_lt_of_le (Nat.lt_add_of_pos_right (by omega : 0 < N.scale)) hl

end Network
end Gap.Adaptive
