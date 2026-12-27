import Gap.MissingOrient
import Gap.QuotientAssembly

/-! # Missing arm incidences, Proposition 12.1

An ordered piece only needs the indicated pair bypasses. Each exceptional
source uses one designated corner's allowance. At a root or with one
exterior exit, one allowance suffices, and the order, the splits, and
the joint law follow from the internal graph hypotheses.
-/

namespace Gap.Missing
open Finset Labelled
open scoped Classical
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {G : SimpleGraph V} {a b : E → V} {S R H D : Finset V}
variable {s t : V}

/-- All charges for an ordered piece, including any prepaid reservations.
The same inequality holds for every joint law on the split graph. -/
theorem ordered_piece (h : Ready a b S R H) (hR : R ⊆ S) (hH : H ⊆ S)
    (hl : ∀ e, a e ≠ b e) (hb : noBridge a b)
    (paid : E → Bool) (ha : ∀ e, a e ∈ S → paid e = false → G.Adj (a e) (b e))
    (rank : V → ℕ) (hd : ∀ e, a e ∈ S → b e ∈ S → rank (b e) < rank (a e)) :
    ∃ (P : V → Finset E) (A : Schedule G a b P S R H),
      A.paid = paid ∧ (∀ e, tail P a e ≠ head P b e) ∧ noBridge (tail P a) (head P b) ∧
      ∀ {I : Type} [Fintype I] (p : I → ℝ) (C : I → Label P → Bool),
        (∑ i, p i) = 1 → (∀ i, Valid P a b (C i)) →
        (∀ e, (∑ i, if C i e then p i else 0) = 2/3) →
        let B := fun i e => C i (.inl e)
        (∀ i, A.Realized (B i)) ∧
        (∑ i, p i * (3 * (length (A.matrix (B i)) + A.proxy (B i)))) ≤
          4 * (S.card : ℝ) + 2 * H.card - 4 * R.card := by
  obtain ⟨P,A,hP,hpaid⟩ := prepare h hR hH paid ha rank hd
  refine ⟨P,A,hpaid,loopless _ _ _ hl,bridgeless _ _ _ hl hP hb,?_⟩
  intro I inst p C hsum hC hm
  exact ⟨fun i => A.realize hl _ (project _ _ _ hl _ (hC i)) (pair_used _ _ _ hP _ (hC i)),
    A.expected p _ hsum (fun e => hm (.inl e))⟩

def outgoing (a b : E → V) (S : Finset V) := univ.filter (fun e => a e ∈ S ∧ b e ∉ S)

/-- The root and single-exit cases of Proposition 12.1 when there is
at least one designated corner. The exterior labels keep their original
orientation. The extra cost is paid only once, even for many corners. -/
theorem root_or_single (hg : ∀ e, G.Adj (a e) (b e)) (hb : noBridge a b)
    (hn : Separation.Nonseparable (induced a b S))
    (hd : ∀ v ∈ S, (inner a b S v).card ≤ 3)
    (hs : s ∈ S) (ht : t ∈ S) (hst : s ≠ t)
    (hout : ∀ e, a e ∈ S → b e ∉ S → a e = t)
    (hlast : (outgoing a b S).card ≤ 1)
    (paid : E → Bool) (hD : D.Nonempty) :
    ∃ (A B : E → V) (P : V → Finset E) (F : Schedule G A B P S (rootSet A t) {s})
        (I : Type) (_ : Fintype I) (p : I → ℝ) (C : I → E → Bool),
      Flip a b A B S ∧ F.paid = paid ∧
      (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧
      (∀ e, (∑ i, if C i e then p i else 0) = 2/3) ∧
      (∀ i v, Even ((inc a b v).filter (fun e => C i e)).card) ∧
      (∀ i, F.Realized (C i)) ∧
      (∑ i, p i * (3 * (length (F.matrix (C i)) + F.proxy (C i)))) ≤
        4 * (S.card : ℝ) + 2 * D.card - (if outgoing a b S = ∅ then 4 else 0) := by
  have eq : univ.filter (fun e => a e = t ∧ b e ∉ S) = outgoing a b S := by
    ext e
    simp only [outgoing,mem_filter,mem_univ,true_and]
    exact ⟨fun he => ⟨he.1.symm ▸ ht,he.2⟩,fun he => ⟨hout e he.1 he.2,he.2⟩⟩
  obtain ⟨A,B,f,hf,hord,hdown,hend⟩ := orient hg hn hd hs ht hst hout (by rw [eq]; exact hlast)
  have hr : rootSet A t ⊆ S := by
    unfold rootSet
    split <;> simp [ht]
  obtain ⟨P,F,hlegal,hpaid⟩ := prepare hord.ready hr (singleton_subset_iff.mpr hs) paid
    (fun e _ _ => hf.host hg e) f hdown
  obtain ⟨I,inst,p,C,hp,hsum,hpar,hpair,hm⟩ :=
    joint _ _ _ hord.loopless hlegal (hf.bridgeless hb)
  refine ⟨A,B,P,F,I,inst,p,C,hf,hpaid,hp,hsum,hm,?_,
    fun i => F.realize hord.loopless _ (hpar i) (hpair i),?_⟩
  · intro i v
    have hi : inc a b v = inc A B v := by
      ext e
      simp only [inc,mem_filter,mem_univ,true_and]
      specialize hf e
      grind
    rw [hi]
    exact hpar _ _
  · apply (F.expected p C hsum hm).trans
    have hc : (1 : ℝ) ≤ D.card := by exact_mod_cast card_pos.mpr hD
    rw [rootSet,hend,eq]
    by_cases h : outgoing a b S = ∅ <;> simp only [h,ite_true,ite_false,card_empty,card_singleton,Nat.cast_zero,Nat.cast_one] <;> linarith

omit [DecidableEq E] in
/-- Exact subtraction of an already paid charge. Its ideal edge
price is recovered from its own marginal with no independence needed. -/
theorem Schedule.net {P : V → Finset E} (A : Schedule G a b P S R H)
    [Fintype I] (p : I → ℝ) (B : I → E → Bool)
    (hs : ∑ i, p i = 1) (hm : ∀ e, (∑ i, if B i e then p i else 0) = 2/3) :
    ∑ i, p i * (3 * length (A.matrix (B i))) ≤
      4 * (S.card : ℝ) + 2 * H.card - 4 * R.card -
      ∑ e ∈ univ.filter (fun e => a e ∈ S ∧ A.paid e), price A.reserve e := by
  have he := A.expected p B hs hm
  simp only [mul_add,sum_add_distrib] at he
  have heq : ∑ i, p i * (3 * A.proxy (B i)) =
      ∑ e ∈ univ.filter (fun e => a e ∈ S ∧ A.paid e), price A.reserve e := by
    simp only [proxy,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl (fun e _ => mean_price p B hs hm _ _)
  rw [heq] at he
  exact le_sub_iff_add_le.mpr he

end
end Gap.Missing
