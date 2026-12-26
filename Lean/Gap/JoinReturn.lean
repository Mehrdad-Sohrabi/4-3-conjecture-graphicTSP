import Gap.JoinReset

/-! # Restoring all the exits of a temporarily rooted member -/
noncomputable section
namespace Gap.Ear.Wiring
open Finset Links Labelled Accounts Contraction Missing Assembly
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {C : Cover G} {X : Wiring C.packing G} {k r : C.Piece}
open Circle.Stem
variable (X : Wiring C.packing G) (k : C.Piece)

variable {t : V} {B r : X.Wire → Bool} {m : Piece V}

def reconnect (r B : X.Wire → Bool) (m : Piece V) : Piece V :=
  fun i j => m i j + matrix X.a X.b (outCount X.a X.b (fiber k) r B) i j

lemma reconnect_length :
    length (X.reconnect k r B m) =
      length m + ∑ e ∈ X.outs k, (copies r B e : ℝ) := by
  let f := outCount X.a X.b (fiber k) r B
  have h : length (X.reconnect k r B m) = length m + length (matrix X.a X.b f) := by
    have hh (i : V) : deg (X.reconnect k r B m) i = deg m i +
        deg (matrix X.a X.b f) i := by simp [deg,reconnect,f,sum_add_distrib]
    simp only [length,hh,sum_add_distrib,Nat.cast_add,add_div]
  rw [h,matrix_length,outs,outgoing,sum_filter]
  simp [f,outCount,outgoing]

lemma reconnect_local (hd : X.Down k) (_ht : t ∈ fiber k)
    (hr : ∃ e ∈ X.outs k, r e = true)
    (h : Local G (X.reset k).a (X.reset k).b (fiber k) {t} (X.reset k).level B m) :
    Local G X.a X.b (fiber k) ∅ X.level B (X.reconnect k r B m) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i j
    unfold reconnect
    rw [matrix_symm,h.symm i j]
  · intro i j hij
    unfold reconnect
    rw [h.host _ _ hij,zero_add]
    apply sum_eq_zero
    intro e _
    have h₁ := X.physical e
    have h₂ := h₁.symm
    split_ifs <;> grind
  · intro v
    have hi := h.parity v
    rw [X.reset_bill] at hi
    have he : deg (X.reconnect k r B m) v =
        deg m v + ∑ e ∈ (inc X.a X.b v).filter (fun e => e ∈ X.outs k), copies r B e := by
      unfold reconnect
      rw [← show deg (matrix X.a X.b (outCount X.a X.b (fiber k) r B)) v =
          ∑ e ∈ (inc X.a X.b v).filter (fun e => e ∈ X.outs k), copies r B e by
        rw [matrix_degree _ _ _ (fun e => (X.physical e).ne),sum_filter];rfl]
      exact sum_add_distrib
    rw [he,split_bill,add_add_add_comm]
    exact hi.add (Nat.even_add.mpr (Terminal.copies_parity r B _))

  intro S hS hne _
  by_cases he : S = fiber k
  · subst S
    obtain ⟨e,he,her⟩ := hr
    obtain ⟨_,ha,hb⟩ := mem_filter.mp he
    refine ⟨_,ha,_,hb,?_,.inr (hd e ha hb)⟩
    apply lt_of_lt_of_le _ (Nat.le_add_left _ _)
    apply matrix_uses
    rw [outCount,ite_eq_left he]
    cases hc : B e <;> simp [copies,hc,her]
  have esc (T : Finset V) (hT : T ⊆ fiber k) (hne : T.Nonempty) (hnt : t ∉ T) :
      ∃ i ∈ T, ∃ j ∈ fiber k, j ∉ T ∧ 0 < m i j := by
    obtain ⟨i,hi,j,hj,hm,hj'⟩ := h.escape T hT hne (by simpa)
    exact ⟨i,hi,j,hj'.resolve_right (by rw [X.reset_level _ _ (hT hi)];omega),hj,hm⟩
  by_cases hs : t ∈ S
  · obtain ⟨i,hi,j,hj,hj',hm⟩ := esc _ sdiff_subset (sdiff_nonempty.mpr
      (fun hh => he (Subset.antisymm hS hh))) (fun h => (mem_sdiff.mp h).2 hs)
    rw [h.symm] at hm
    exact ⟨j,not_not.mp (fun h => hj' (mem_sdiff.mpr ⟨hj,h⟩)),i,(mem_sdiff.mp hi).2,
      Nat.add_pos_left hm _,.inl (mem_sdiff.mp hi).1⟩
  obtain ⟨i,hi,j,hj,hj',hm⟩ := esc _ hS hne hs
  exact ⟨i,hi,j,hj',Nat.add_pos_left hm _,.inl hj⟩

end Gap.Ear.Wiring

