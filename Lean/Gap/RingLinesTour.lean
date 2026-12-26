import Gap.RingLinesCharge

/-!
# Tour bound from a ring matching

When at least one ring is present, an exposed vertex has degree at most
one in the resulting packing. Starting there saves a leaf in the first
component. Consequently three rings and unpaid cycles in total fit the
weak rounding bound, provided at least one of the three is a ring.
-/
noncomputable section
namespace Gap.RingLines
open Finset Slots Forest Lines
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G F : SimpleGraph V} {C : Cover G}

/-- A first branch with a saving of k can be completed without using
that saving on any later component. -/
theorem extend_tree {w : V → ℕ} (hg : G.Connected) (hf : F ≤ G) (hd : DegreeTwo F)
    (hw : Charge F w) {S : Finset V} {p : V → V} {d : V → ℕ} {r : V} {k : ℕ}
    (hc : Forest.Closed F S) (hp : Branch G S r p d)
    (hs : (tips S p).card + k ≤ ∑ i ∈ S, w i) :
    ∃ T : Rooted G, T.r = r ∧ T.count + k ≤ ∑ i, w i := by
  let P := fun A => Forest.Closed F A ∧
    ∃ q e, Branch G A r q e ∧ (tips A q).card + k ≤ ∑ i ∈ A, w i
  obtain ⟨A,⟨ha,q,e,hq,hprice⟩,hmax⟩ := Numbering.maximal_set P ⟨S,hc,p,d,hp,hs⟩
  have hall : A = univ := by
    by_contra he
    obtain ⟨u,hu,v,hv,huv⟩ := crossing hg hq.root he
    obtain ⟨B,hdis,hcB,b,g,hg',hcost⟩ := next_branch hd hw ha hv
    obtain ⟨Q,D,hQ,h₁,_,h₂⟩ := hq.join (hg'.mono hf) hdis hu huv
    have hnew : P (A ∪ B) := by
      refine ⟨?_,Q,D,hQ,?_⟩
      · intro i hi j hij
        exact (mem_union.mp hi).elim (fun h => mem_union_left _ (ha _ h _ hij))
          (fun h => mem_union_right _ (hcB _ h _ hij))
      rw [sum_union hdis]
      have := tips_join hg'.fixed h₁ h₂
      omega
    have := hmax _ hnew
    rw [card_union_of_disjoint hdis] at this
    have := card_pos.mpr (show B.Nonempty from ⟨v,hg'.root⟩)
    omega
  subst A
  refine ⟨⟨q,r,e,hq.fixed,fun i => hq.lower i (mem_univ _),fun i => hq.edge i (mem_univ _)⟩,rfl,?_⟩
  apply le_trans _ hprice
  apply Nat.add_le_add_right
  apply card_le_card
  intro v hv
  refine mem_filter.mpr ⟨mem_univ _,eq_empty_of_forall_notMem ?_⟩
  intro j hj
  change v ∈ leaves q r at hv
  simp only [leaves, mem_filter] at hv
  exact hv.2.2 ⟨j,(mem_filter.mp hj).2⟩

/-- An endpoint of a path needs at most one leaf for its entire component. -/
theorem start_at_endpoint {w : V → ℕ} (hg : G.Connected) (hf : F ≤ G) (hd : DegreeTwo F)
    (hw : Charge F w) {r : V} (hr : (neigh F r).card ≤ 1) :
    ∃ T : Rooted G, T.r = r ∧ T.count + 1 ≤ ∑ i, w i := by
  obtain ⟨S,_,hc,p,d,h⟩ := Forest.component (F:=F) (r:=r) (S:=∅)
    (by intro i hi; contradiction) (notMem_empty r)
  have ht := (branch_bound h hd).trans (max_le le_rfl hr)
  have hv := path_price hd hw hc (fun hh => by have := hh r h.root; omega)
  exact extend_tree hg hf hd hw hc (h.mono hf) (by omega)

theorem Completion.tree (h : Completion C F) (hg : G.Connected) :
    ∃ T : Rooted G, T.count + (if (cycles C.F ∅).Nonempty then 1 else 0) ≤
      C.defect + (cycles C.F ∅).card + (cycles F C.P).card := by
  by_cases hr : (cycles C.F ∅).Nonempty
  · obtain ⟨r,hr'⟩ := hr
    have he : (neigh F r).card ≤ 1 := by
      have ht := h.missing r
      rw [ite_eq_left hr'] at ht
      omega
    obtain ⟨T,_,hb⟩ := start_at_endpoint hg h.host h.degree (charge F C.P) he
    rw [ite_eq_left (show (cycles C.F ∅).Nonempty from ⟨r,hr'⟩)]
    exact ⟨T,hb.trans h.bound⟩
  · obtain ⟨r⟩ := hg.nonempty
    obtain ⟨T,_,hb⟩ := Lines.tree hg h.host h.degree (charge F C.P) r
    rw [ite_eq_right hr]
    exact ⟨T,hb.trans h.bound⟩

/-- Count the remaining extra leaf charges after starting at an exposed site. -/
def excess (C : Cover G) (F : SimpleGraph V) : ℕ :=
  ((cycles C.F ∅).card - 1) + (cycles F C.P).card

theorem Completion.tour (h : Completion C F)
    (hn : 3 ≤ Fintype.card V) (hg : TwoConnected G) :
    ∃ t, Tour G t ∧ 3 * length t ≤
      4 * ((Fintype.card V : ℝ) - 1) + 2 * (C.defect + (excess C F : ℝ)) := by
  obtain ⟨T,hb⟩ := h.tree (hg.connected hn)
  have he : T.count ≤ C.defect + excess C F := by
    simp only [← card_pos] at hb
    unfold excess
    split at hb <;> omega
  obtain ⟨t,ht,hc⟩ := tree_bound hn hg T
  refine ⟨t,ht,hc.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by norm_num)))⟩
  exact_mod_cast he

theorem tour (C : Cover G) (hn : 3 ≤ Fintype.card V) (hg : TwoConnected G) :
    ∃ (F : SimpleGraph V), ∃ t, Completion C F ∧ Tour G t ∧ 3 * length t ≤
      4 * ((Fintype.card V : ℝ) - 1) + 2 * (C.defect + (excess C F : ℝ)) := by
  obtain ⟨F,h⟩ := complete C
  obtain ⟨t,ht,hc⟩ := h.tour hn hg
  exact ⟨F,t,h,ht,hc⟩

/-- A single ring and no unpaid cycle after matching suffice for the
full rounding inequality, including the saving at the root. -/
theorem exact_rounding (hn : 3 ≤ Fintype.card V) (hg : TwoConnected G)
    (h : Completion C F) (he : excess C F = 0) :
    ∃ t, Tour G t ∧ 3 * length t ≤ 4 * ((Fintype.card V : ℝ) - 1) + 2 * C.defect := by
  simpa [he] using h.tour hn hg

theorem few_rounding (hn : 3 ≤ Fintype.card V) (hg : TwoConnected G)
    (h : Completion C F) (he : excess C F ≤ 2) :
    ∃ t, Tour G t ∧ 3 * length t ≤ 4 * (Fintype.card V : ℝ) + 2 * C.defect := by
  obtain ⟨t,ht,hc⟩ := h.tour hn hg
  exact ⟨t,ht,by linarith [show (excess C F : ℝ) ≤ 2 by exact_mod_cast he]⟩

end Gap.RingLines
