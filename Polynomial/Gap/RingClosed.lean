import Gap.AccountsTerminal

/-! # A closed tour when at most one site can be active -/
namespace Gap.Accounts
open Finset Labelled Missing Assembly Circle.Stem
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : SimpleGraph V} {a b : E → V} {rank : V → ℕ} {S R H : Finset V}
  {s t : V}

variable {I : Type} [Fintype I] {p : I → ℝ} {B : I → E → Bool} {r : E → Bool}

theorem append_rooted {B : E → Bool} (hg : ∀ e, G.Adj (a e) (b e)) (ho : Descends a b S rank)
    (hr : Disjoint S R → ∃ e ∈ outgoing a b S, r e = true) {m : Piece ↥S}
    (hsym : ∀ i j, m i j = m j i)
    (hsupp : ∀ i j : ↥S, ¬ G.Adj i.val j.val → m i j = 0)
    (hev : ∀ i : ↥S, Even (deg m i + marks a b S B i.val))
    (hconn : ∀ T, T.Nonempty → T ≠ univ → 0 < cut m T) :
    Local G a b S R rank B (append a b S r B m) := by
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
  intro T hT ht hD
  by_cases he : T = S
  · subst T
    obtain ⟨e,he,her⟩ := hr hD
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

theorem closed_at (hg : ∀ e, G.Adj (a e) (b e)) (ho : Descends a b S rank)
    (hr : Disjoint S R → ∃ e ∈ outgoing a b S, r e = true)
    {K : SimpleGraph ↥S} (hhost : ∀ i j : ↥S, K.Adj i j → G.Adj i.val j.val)
    (hn : ∀ v ∈ S, v ≠ t → ¬ Safe a b v (fun e => decide (e ∈ Missing.inner a b S v)))
    {c : Piece ↥S} (hc : Tour K c) :
    GateCan G a b S R rank (3 * length c + ∑ e ∈ outgoing a b S, price r e) := by
  refine ⟨fun _ => ∅,fun _ h => by simp at h,?_⟩
  intro I inst p B hw _
  refine ⟨fun i => append a b S r (B i) c,?_,?_⟩
  · intro i
    refine append_rooted hg ho hr hc.1 (fun x y h => hc.supp x y (mt (hhost x y) h)) ?_ hc.conn
    have hl := fun e => (hg e).ne
    have he (v : V) (hv : v ≠ t) : Even (marks a b S (B i) v) := by
      by_cases h : v ∈ S
      · exact no_split_even hl (hw.even i) (filter_subset _ _) (hn v h hv)
      have hz : Missing.inner a b S v = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro e he
        simp only [Missing.inner,inc,mem_filter] at he
        grind
      simp [marks,hz]
    intro j
    apply (hc.even j).add
    by_cases h : j.val = t
    · rw [h]
      have hx := even_total (S:=S) (B:=B i) hl
      rw [← add_sum_erase _ _ (mem_univ t),Nat.even_add] at hx
      exact hx.mpr (even_sum _ (fun v hv => he v (mem_erase.mp hv).1))
    exact he _ h
  rw [append_price hw (fun _ => c),← sum_mul,hw.prob,one_mul]

end
end Gap.Accounts

