import Gap.AdaptiveStretch

/-! # The cost of the subdivisions and the mean cost of a policy -/
noncomputable section
namespace Gap.Adaptive.Policy
open Finset GraphicTSP GraphicTSP.Matching Obstruction Peripheral Flexible Labelled Terminal
open scoped Classical
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {G : SimpleGraph V}
    {J : MGraph} {b : J.Edge} {φ : E → J.Edge} {z c i : ℕ} {s t v : V}
    (N : Network G J (· ≠ b) φ) {B : J.Edge → Bool} {D : J.Edge → Prop}

def finalEdges := univ.filter fun e => N.base (N.d e) ≠ none

omit [Fintype V] in
lemma last_one (h : Regular J) (f : J.Edge) (hf : f ≠ b) :
    ∃ e ∈ finalEdges N, φ e = f ∧ ∀ g ∈ finalEdges N, φ g = f → g = e := by
  obtain ⟨e,he,hv,hu⟩ := N.unique_start (fun _ => 0) h.wf f hf
  simp [Network.tail,Network.forward,rear] at hv hu
  exact ⟨e,mem_filter.mpr ⟨mem_univ _,by simp [hv]⟩,he,fun g hg he' =>
    by_contra fun hn => (mem_filter.mp hg).2 (hu g he' hn)⟩

omit [Fintype V] in
lemma repack (h : Regular J) (F : J.Edge → ℝ) :
    (∑ e ∈ finalEdges N, F (φ e)) = ∑ f ∈ univ.erase b, F f := by
  apply sum_bij (fun e _ => φ e)
  · exact fun e _ => mem_erase.mpr ⟨N.runs e,mem_univ _⟩
  · intro e he g hg hfg
    obtain ⟨i,_,_,hu⟩ := last_one N h _ (N.runs g)
    exact (hu _ he hfg).trans (hu _ hg rfl).symm
  · intro f hf
    obtain ⟨e,he,hf,_⟩ := last_one N h _ (mem_erase.mp hf).1
    exact ⟨e,he,hf⟩
  exact fun _ _ => rfl

omit [Fintype V] in
lemma final_count (h : Regular J) :
    ((finalEdges N).card : ℝ) = Fintype.card J.Edge - (1 : ℝ) := by
  have hh := repack N h (fun _ => 1)
  rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one,mul_one,
    card_erase_of_mem (mem_univ _),Nat.cast_sub (card_pos.mpr ⟨b,mem_univ _⟩),card_univ] at hh
  exact hh

lemma node_count (h : Regular J) (hb : Joins b z c) (hs : N.base s = some z)
    (ht : N.base t = some c) :
    (univ.filter fun v => N.base v ≠ none).card = J.verts.toFinset.card := by
  let idx := fun v => (N.base v).getD 0
  have eq (v) (hv : N.base v ≠ none) : N.base v = some (idx v) := by
    unfold idx;cases he : N.base v <;> simp_all
  apply card_bij (fun v _ => idx v)
  · exact fun v hv => List.mem_toFinset.mpr (N.nodes v _ (eq v (mem_filter.mp hv).2)).1
  · intro v hv w hw h'
    exact N.unique v w _ ((eq v (mem_filter.mp hv).2).trans (congrArg some h'))
      (eq w (mem_filter.mp hw).2)
  intro i hi
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < (star J i).card by
    rw [show (star J i).card = 3 from h.cubic _ (List.mem_toFinset.mp hi)];decide)
  have hit : ∃ v, N.base v = some i := by
    by_cases hh : e = b
    · subst e
      rcases (incident_ends hb _).mp (mem_star.mp he) with rfl|rfl
      · exact ⟨s,hs⟩
      exact ⟨t,ht⟩
    exact N.full _ hh _ (mem_star.mp he)
  obtain ⟨v,hv⟩ := hit
  exact ⟨v,mem_filter.mpr ⟨mem_univ _,by simp [hv]⟩,by simp [idx,hv]⟩

lemma inner_count : (univ.filter fun e => N.base (N.d e) = none).card =
    (univ.filter fun v => N.base v = none).card := by
  apply card_bij (fun e _ => N.d e)
  · exact fun e he => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2⟩
  · intro e he f _ h'
    obtain ⟨a,d,ha,_,_,hi⟩ := N.inner _ (mem_filter.mp he).2
    have key (g) (hg : N.d g = N.d e) : g = d := by
      have hm : g ∈ inc N.a N.d (N.d e) := mem_filter.mpr ⟨mem_univ _,.inr hg⟩
      rw [hi,mem_insert,mem_singleton] at hm
      exact hm.resolve_left (fun heq => (N.adj g).ne ((congrArg N.a heq).trans (ha.trans hg.symm)))
    exact (key e rfl).trans (key f h'.symm).symm
  intro v hv
  obtain ⟨_,g,_,hg,_⟩ := N.inner _ (mem_filter.mp hv).2
  exact ⟨g,mem_filter.mpr ⟨mem_univ _,by rw [hg]; exact (mem_filter.mp hv).2⟩,hg⟩

lemma price_body (h : Regular J) (hb : Joins b z c) (hs : N.base s = some z)
    (ht : N.base t = some c) :
    ∑ e, Labelled.price (body N) e = 4 * (Fintype.card V : ℝ) - J.verts.toFinset.card - 2 := by
  have edge_eq := card_filter_add_card_filter_not (s:=univ) (fun e => N.base (N.d e) = none)
  have vert_eq := card_filter_add_card_filter_not (s:=univ) (fun v => N.base v = none)
  rw [inner_count N,card_univ] at edge_eq
  rw [node_count N h hb hs ht,card_univ] at vert_eq
  have eq : (Fintype.card E : ℝ) + J.verts.toFinset.card =
      (Fintype.card V : ℝ) + (finalEdges N).card := by
    unfold finalEdges
    exact_mod_cast (show Fintype.card E + J.verts.toFinset.card =
      Fintype.card V + (univ.filter fun e => ¬ N.base (N.d e) = none).card by
        rw [← edge_eq,← vert_eq]; omega)
  have point (e) : Labelled.price (body N) e =
      (4 : ℝ) - if N.base (N.d e) ≠ none then 2 else 0 := by
    by_cases he : N.base (N.d e) = none <;> norm_num [body,Labelled.price,he]
  rw [sum_congr rfl (fun e _ => point e),sum_sub_distrib,← sum_filter,
    sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,card_univ]
  change (Fintype.card E : ℝ) * 4 - (finalEdges N).card * (2 : ℝ) = _
  linarith [labels h,final_count N h]

lemma size (h : Regular J) (hr : Run b B D) :
    length (realise N B D) =
      (∑ e : E, (copies (body N) (B ∘ φ) e : ℝ)) + 2 * charge D := by
  have he (e) : (mult N B D e : ℝ) =
      (copies (body N) (B ∘ φ) e : ℝ) + 2 *
        (if N.base (N.d e) ≠ none then (if D (φ e) then 1 else 0) else 0) := by
    by_cases hd : D (φ e)
    · have hb' := hr.disjoint _ hd
      by_cases h' : N.base (N.d e) = none <;> norm_num [mult,reserve,body,copies,hb',h',hd]
    cases hb' : B (φ e) <;> by_cases h' : N.base (N.d e) = none <;>
      norm_num [mult,reserve,body,copies,hb',h',hd]
  have hs := repack N h (fun e => if D e then 1 else 0)
  rw [realise,matrix_length,sum_congr rfl (fun e _ => he e),sum_add_distrib,← mul_sum,← sum_filter]
  unfold finalEdges at hs
  rw [hs,charge,← add_sum_erase _ _ (mem_univ b),ite_eq_right hr.off,zero_add]

lemma expected (h : Regular J) (hb : Joins b z c) (hs : N.base s = some z)
    (ht : N.base t = some c) {I : Type} [Fintype I] {p : I → ℝ}
    {B : I → J.Edge → Bool} {D : I → J.Edge → Prop}
    (hl : Law J p B) (hr : ∀ i, Run b (B i) (D i)) :
    (∑ i, p i * (3 * length (realise N (B i) (D i)))) =
      4 * (Fintype.card V : ℝ) - J.verts.toFinset.card - 2 +
      6 * ∑ i, p i * charge (D i) := by
  have hh (i) := size N h (hr i)
  simp only [hh,mul_add,mul_sum,sum_add_distrib]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun i e => p i * (3 * (copies (body N) (B i ∘ φ) e : ℝ)))]
  have hm (e) := mean_price p (fun i => B i ∘ φ) hl.total (fun e => hl.marginals _) (body N) e
  rw [sum_congr rfl (fun e _ => hm e),price_body N h hb hs ht]
  congr 1
  apply sum_congr rfl
  intro i _
  ring

end Gap.Adaptive.Policy
