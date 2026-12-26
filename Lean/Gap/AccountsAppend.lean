import Gap.AccountsIsolation
import Gap.MissingGate

/-! # Lifting an internal connected solution and reserving an external edge -/
namespace Gap.Accounts
open Finset Labelled Missing Assembly Circle.Stem
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : SimpleGraph V} {a b : E → V} {rank : V → ℕ} {S R H : Finset V}
  {s t : V}

variable {B r : E → Bool}

def outCount (a b : E → V) (S : Finset V) (r B : E → Bool) (e : E) :=
  if e ∈ outgoing a b S then copies r B e else 0

def append (a b : E → V) (S : Finset V) (r B : E → Bool)
    (m : Piece ↥S) : Piece V := fun i j =>
  Blocks.extend m i j + matrix a b (outCount a b S r B) i j

theorem append_length (m : Piece ↥S) :
    length (append a b S r B m) =
      length m + ∑ e ∈ outgoing a b S, (copies r B e : ℝ) := by
  have h : length (append a b S r B m) =
      length m + length (matrix a b (outCount a b S r B)) := by
    have hh (i : V) : deg (append a b S r B m) i = deg (Blocks.extend m) i +
        deg (matrix a b (outCount a b S r B)) i := by simp [deg,append,sum_add_distrib]
    simp only [length,hh,sum_add_distrib,Blocks.total_extend,Nat.cast_add,add_div]
  rw [h,matrix_length,outgoing,sum_filter]
  simp [outCount,outgoing]

omit [Fintype V] in
theorem split_bill (v : V) :
    bill a b S B v = marks a b S B v +
      (((inc a b v).filter (fun e => e ∈ outgoing a b S)).filter (fun e => B e)).card := by
  simp only [bill,marks,Missing.inner,filter_filter,card_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  by_cases ha : a e ∈ S <;> by_cases hb : b e ∈ S <;> simp [outgoing,ha,hb]

theorem append_parity (hl : ∀ e, a e ≠ b e) {m : Piece ↥S}
    (h : ∀ i : ↥S, Even (deg m i + marks a b S B i.val)) (v : V) :
    Even (deg (append a b S r B m) v + bill a b S B v) := by
  have hi : Even (deg (Blocks.extend m) v + marks a b S B v) := by
    rw [Blocks.deg_extend]
    by_cases hv : v ∈ S
    · rw [dite_eq_left hv]
      exact h ⟨_,hv⟩
    have hz : Missing.inner a b S v = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      simp only [Missing.inner,inc,mem_filter] at he
      grind
    simp [marks,hv,hz]
  have hd : deg (append a b S r B m) v =
      deg (Blocks.extend m) v + ∑ e ∈ (inc a b v).filter (fun e => e ∈ outgoing a b S), copies r B e := by
    unfold append
    rw [← show deg (matrix a b (outCount a b S r B)) v =
        ∑ e ∈ (inc a b v).filter (fun e => e ∈ outgoing a b S), copies r B e by
      rw [matrix_degree _ _ _ hl,sum_filter]; rfl]
    exact sum_add_distrib
  rw [hd,split_bill,add_add_add_comm]
  exact hi.add (Nat.even_add.mpr (Terminal.copies_parity r B _))

theorem append_local (hg : ∀ e, G.Adj (a e) (b e)) (ho : Descends a b S rank)
    (hr : ∃ e ∈ outgoing a b S, r e = true) {m : Piece ↥S}
    (hsym : ∀ i j, m i j = m j i)
    (hsupp : ∀ i j : ↥S, ¬ G.Adj i.val j.val → m i j = 0)
    (hev : ∀ i : ↥S, Even (deg m i + marks a b S B i.val))
    (hconn : ∀ T, T.Nonempty → T ≠ univ → 0 < cut m T) :
    Local G a b S ∅ rank B (append a b S r B m) := by
  refine ⟨?_,?_,append_parity (fun e => (hg e).ne) hev,?_⟩
  · intro i j
    unfold append
    rw [matrix_symm]
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [Blocks.extend,hi,hj]
    exact hsym _ _
  · intro i j hij
    unfold append
    have he : Blocks.extend m i j = 0 := by
      by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [Blocks.extend,hi,hj]
      exact hsupp ⟨i,hi⟩ ⟨j,hj⟩ hij
    rw [he,zero_add]
    apply sum_eq_zero
    intro e _
    have h₁ := hg e
    have h₂ := h₁.symm
    split_ifs <;> grind
  intro T hT ht _
  by_cases he : T = S
  · subst T
    obtain ⟨e,he,her⟩ := hr
    obtain ⟨_,ha,hb⟩ := mem_filter.mp he
    refine ⟨_,ha,_,hb,?_,.inr (ho e ha hb)⟩
    apply lt_of_lt_of_le _ (Nat.le_add_left _ _)
    apply matrix_uses
    rw [outCount,ite_eq_left he]
    cases hc : B e <;> simp [copies,hc,her]
  obtain ⟨u,hu⟩ := ht
  have ht' : (Blocks.shore S T).Nonempty :=
    ⟨⟨u,hT hu⟩,Blocks.mem_shore.mpr hu⟩
  have hn : Blocks.shore S T ≠ univ := by
    intro hh
    apply he
    exact Subset.antisymm hT (fun x hx => Blocks.mem_shore.mp
      (show (⟨x,hx⟩ : ↥S) ∈ Blocks.shore S T by simp only [hh,mem_univ]))
  have hp := hconn _ ht' hn
  by_contra! hz
  apply hp.ne'
  apply sum_eq_zero
  intro i hi
  apply sum_eq_zero
  intro j hj
  have hm := hz i.val (Blocks.mem_shore.mp hi) j.val (mt Blocks.mem_shore.mpr (mem_compl.mp hj))
  by_contra hh
  have he : 0 < Blocks.extend m i.val j.val := by
    simpa [Blocks.extend] using Nat.pos_of_ne_zero hh
  exact (hm (Nat.add_pos_left he _)).1 j.property

end
end Gap.Accounts
