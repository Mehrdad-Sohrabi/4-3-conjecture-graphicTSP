import Gap.SourceRealize

/-!
# One outgoing reservation, ordinary or protected

A protected exit has a cubic copy outside the replaced vertex.
Its third edge is a zero-length stem assigned to the outgoing site.
The sum of the two physical exit multiplicities equals the cost of a
reservation on that stem, including its parity, in every outcome.
-/
noncomputable section
namespace Gap.Source
open Finset Labelled Circle
open scoped Classical
variable {X V D I : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    [Fintype D] [Fintype I] {G : SimpleGraph V} {p : V} {corners : Finset V}
    {L : Exterior X V D} {C : D → Bool} {m : V → V → ℕ}
    {e f g : D}

structure Exit (L : Exterior X V D) (p : V) (e : D) : Prop where
  incident : e ∈ inc L.a L.b L.z
  site : L.site e = p

structure Protected (L : Exterior X V D) (p : V) (e f g : D) extends Exit L p e where
  x : X
  other : x ≠ L.z
  ef : e ≠ f
  eg : e ≠ g
  fg : f ≠ g
  triple : inc L.a L.b x = {e,f,g}

omit [Fintype X] [Fintype I] in
theorem Outcome.protected (h : Outcome G L C m) (he : Protected L p e f g) :
    (C f).toNat + (C g).toNat = reserved (C e) := by
  have hd : (inc L.a L.b he.x).card = 3 := by
    rw [he.triple,card_insert_of_notMem (by simp [he.ef,he.eg]),card_pair he.fg]
  have hs := h.saturation _ he.other hd
  rw [chosen,he.triple,card_filter,sum_insert (by simp [he.ef,he.eg]),
    sum_pair he.fg] at hs
  cases he' : C e <;> cases hf : C f <;> cases hg : C g <;>
    simp [he',hf,hg] at hs <;> decide

omit [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X] [Fintype D] in
theorem mean_reserved {w : I → ℝ} {B : I → D → Bool} (hs : ∑ i, w i = 1)
    (he : (∑ i, if B i e then w i else 0) = 2/3) :
    (∑ i, w i * (3 * (reserved (B i e) : ℝ))) = 4 := by
  have h : (∑ i, w i * (3 * (reserved (B i e) : ℝ))) =
      (∑ i, w i) * 6 - (∑ i, if B i e then w i else 0) * 3 := by
    rw [sum_mul,sum_mul,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    cases h : B i e <;> norm_num [reserved] ; ring
  rw [h,hs,he]
  norm_num

/-- A common law under which the internal tour reaches the specified
exit and the total mean cost, including that exit, is at most 4n/3. -/
theorem ordinary (h : Input G p corners L.Effective) (_he : Exit L p e) :
    ∃ (I : Type) (_ : Fintype I) (w : I → ℝ) (B : I → D → Bool) (M : I → V → V → ℕ),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∀ d, (∑ i, if B i d then w i else 0) = 2/3) ∧
      (∀ i, Outcome G L (B i) (M i)) ∧
      (∀ i, 0 < reserved (B i e) ∧ reserved (B i e) % 2 = (B i e).toNat) ∧
      ∑ i, w i * (length (M i) + reserved (B i e)) ≤ 4 * (Fintype.card V : ℝ) / 3 := by
  obtain ⟨I,inst,w,B,M,hp,hs,hm,ho,ht⟩ := (one_site h).network
  refine ⟨I,inst,w,B,M,hp,hs,hm,ho,fun _ => reserved_spec _,?_⟩
  have hr := mean_reserved hs (hm e)
  simp only [mul_add,sum_add_distrib]
  simp_rw [mul_left_comm (w _) 3,← mul_sum] at ht hr
  linarith

theorem protected_pair (h : Input G p corners L.Effective) (he : Protected L p e f g) :
    ∃ (I : Type) (_ : Fintype I) (w : I → ℝ) (B : I → D → Bool) (M : I → V → V → ℕ),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∀ d, (∑ i, if B i d then w i else 0) = 2/3) ∧
      (∀ i, Outcome G L (B i) (M i)) ∧
      (∀ i, 0 < (B i f).toNat + (B i g).toNat ∧
        ((B i f).toNat + (B i g).toNat) % 2 = (B i e).toNat) ∧
      ∑ i, w i * (length (M i) + ((B i f).toNat + (B i g).toNat : ℕ)) ≤
        4 * (Fintype.card V : ℝ) / 3 := by
  obtain ⟨I,inst,w,B,M,hp,hs,hm,ho,hpos,ht⟩ := ordinary h he.toExit
  refine ⟨I,inst,w,B,M,hp,hs,hm,ho,?_,?_⟩
  · intro i
    rw [(ho i).protected he]; exact hpos _
  simp_rw [fun i => (ho i).protected he]
  exact ht

end Gap.Source
