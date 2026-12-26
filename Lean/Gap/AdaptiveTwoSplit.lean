import Gap.AdaptiveTwoOrder

/-! Lexicographic refinement for two disjoint shores. -/

noncomputable section
namespace Gap.Adaptive
open Finset Labelled Missing Assembly Accounts Circle.Stem
open scoped Classical
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : SimpleGraph V} {a b A D : E → V} {rank g : V → ℕ} {S Z T U : Finset V}
  {s t q u : V}

theorem two_split_capacity (hg : ∀ e, G.Adj (a e) (b e))
    (ho : Descends a b S rank) (hlevel : ∀ v ∈ S, ∀ w ∈ S, rank v = rank w)
    (hn : Separation.Nonseparable (induced a b S))
    (hz : Z ⊆ S) (hT : T ⊆ S) (hdis : Disjoint Z T)
    (hs : s ∈ Z) (ht : t ∈ S) (ht' : t ∉ Z) (ht'' : t ∉ T)
    (hq : q ∉ Z) (hq' : q ∉ T) (h₀ : T.Nonempty)
    (hc : (crosses a b S Z).card ≤ 2) (hc' : (crosses a b S T).card ≤ 2)
    (hoff : ∀ e, a e ∈ T → b e ∈ S)
    (hlast : (ports a b S t).card = 1)
    (hports : ∀ v ∈ S, v ≠ t → (Missing.inner a b S v).card + (ports a b S v).card ≤
      3 + if v = q then 1 else 0)
    (first : ∀ A D, Flip a b A D S → (∀ e, A e ∈ S → D e ∈ Z → A e ∈ Z) →
      ∀ f, Descends A D Z f → GateCan G A D Z ∅ f (4 * (Z.card : ℝ)))
    (second : ∀ A D, Flip a b A D S → (∃ e, outgoing A D T = {e}) →
      ∀ f, Descends A D T f → GateCan G A D T ∅ f (4 * (T.card : ℝ) - 2)) :
    GateCan G a b S ∅ rank (4 * (S.card : ℝ)) := by
  obtain ⟨A,D,g,hf,hdn,he,hnext,hprev⟩ := rank_internal hg hn (hz hs) ht
    (ne_of_mem_of_not_mem hs ht')
  change exits A t = ports a b S t at he
  have hdir := force_out hz hs ht ht' hc hf hdn he hnext hprev
  obtain ⟨u,hu,hmin⟩ := exists_min_image T g h₀
  obtain ⟨e,hout,ha,_⟩ := middle_shore hf hdn hnext hprev hT (disjoint_left.mp hdis hs)
    ht'' hc' hoff hu hmin
  have h₁ : Descends A D S rank := by
    intro e ha hb
    specialize hf e
    specialize ho e
    grind
  have hnz := disjoint_right.mp hdis hu
  have hns : s ≠ u := ne_of_mem_of_not_mem hs hnz
  have hqs : q ≠ s := (ne_of_mem_of_not_mem hs hq).symm
  have hqu : q ≠ u := (ne_of_mem_of_not_mem hu hq').symm
  let owner (v : V) := if v ∈ Z then s else if v ∈ T then u else v
  let cell (k : V) := S.filter (fun v => owner v = k)
  let f (k : V) := if k = s then univ.sup g + 1 else g k
  let cost (k : V) : ℝ := 4 * ((cell k).card : ℝ) + (if q = k then 2 else 0) -
    (if u = k then 2 else 0)
  have hmem (v k : V) : v ∈ cell k ↔ v ∈ S ∧ owner v = k := mem_filter
  have hz' (v : V) : owner v = s ↔ v ∈ Z := by
    simp only [owner]; split_ifs <;> grind
  have hu' (v : V) : owner v = u ↔ v ∈ T := by
    have h : v ∈ Z → v ∉ T := fun hh => disjoint_left.mp hdis hh
    simp only [owner]; split_ifs <;> grind
  have hz₁ : cell s = Z := by ext; rw [hmem,hz']; exact and_iff_right_of_imp fun hh => hz hh
  have hu₁ : cell u = T := by ext; rw [hmem,hu']; exact and_iff_right_of_imp fun hh => hT hh
  have hdown (k : V) : Descends A D (cell k) (refineRank S rank owner f) := by
    apply finer (f:=f) hmem hlevel h₁ _ k
    intro d ha' hb' hne
    have hw : D d ∉ Z := fun hh => hne (((hz' _).mpr (hdir _ ha' hh)).trans ((hz' _).mpr hh).symm)
    have hl : f (owner (D d)) ≤ g (D d) := by
      unfold f
      rw [ite_eq_right (mt (hz' _).mp hw)]
      by_cases h : D d ∈ T
      · rw [(hu' _).mpr h]; exact hmin _ h
      simp [owner,h,hw]
    by_cases hx : A d ∈ Z
    · rw [(hz' _).mpr hx]
      rw [show f s = univ.sup g + 1 by simp [f]]
      exact Nat.lt_succ_of_le (hl.trans (le_sup (mem_univ _)))
    have hown : owner (A d) = A d := by
      by_cases h : A d ∈ T
      · have hn : D d ∉ T := fun hh => hne (((hu' _).mpr h).trans ((hu' _).mpr hh).symm)
        have he' : d ∈ outgoing A D T := mem_filter.mpr ⟨mem_univ _,h,hn⟩
        rw [hout,mem_singleton] at he'
        exact ((hu' _).mpr h).trans (he'.symm ▸ ha.symm)
      simp [owner,h,hx]
    unfold f
    rw [ite_eq_right (mt (hz' _).mp hx),hown]
    exact hl.trans_lt (hdn d ha' hb')
  have paid (k : V) : GateCan G A D (cell k) ∅ (refineRank S rank owner f) (cost k) := by
    have hdd := hdown k
    by_cases hk : k = s
    · subst k
      simp only [cost,hz₁,ite_eq_right hqs,ite_eq_right hns.symm,add_zero,sub_zero] at hdd ⊢
      exact first A D hf hdir _ hdd
    by_cases hk' : k = u
    · subst k
      simp only [cost,hu₁,ite_eq_right hqu,ite_true,add_zero] at hdd ⊢
      exact second A D hf ⟨e,hout⟩ _ hdd
    have hs' : s ∉ cell k := fun hh => hk (((hmem _ _).mp hh).2.symm.trans ((hz' _).mpr hs))
    have hsub : cell k ⊆ S := filter_subset _ _
    have hr := outside_ready_capacity hg hn hf he hnext hprev hlast hports hs' hsub
    have hx : Flip A D A D (cell k) := fun _ => .inl ⟨rfl,rfl⟩
    apply (ordered (hf.host hg) hdd hx hr (empty_subset _) inter_subset_left g
      (fun e h1 h2 => hdn e (hsub h1) (hsub h2))).gate.mono
    unfold cost
    rw [ite_eq_right (Ne.symm hk'),card_empty,Nat.cast_zero,mul_zero,sub_zero,sub_zero]
    by_cases h : q ∈ cell k
    · have heq : q = k := by simpa [owner,hq,hq'] using ((hmem _ _).mp h).2
      rw [inter_eq_right.mpr (singleton_subset_iff.mpr h),heq,card_singleton,Nat.cast_one,ite_eq_left rfl,mul_one]
    have he' : cell k ∩ {q} = ∅ := by ext; simp;grind
    rw [he',card_empty,Nat.cast_zero,mul_zero]
    split <;> linarith
  have hh := refine_rule hmem hlevel (root:=fun _ => ∅) (R:=∅) (fun _ => Subset.rfl) hf cost paid
  have hsum : ∑ k, (cell k).card = S.card := by
    simp only [cell,card_filter]
    rw [sum_comm]
    simp
  have hm : ∑ k, cost k = 4 * (S.card : ℝ) := by
    unfold cost
    rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← Nat.cast_sum,hsum]
    simp
  rwa [hm] at hh
theorem two_split (hg : ∀ e, G.Adj (a e) (b e))
    (ho : Descends a b S rank) (hlevel : ∀ v ∈ S, ∀ w ∈ S, rank v = rank w)
    (hn : Separation.Nonseparable (induced a b S))
    (hz : Z ⊆ S) (hT : T ⊆ S) (hdis : Disjoint Z T)
    (hs : s ∈ Z) (ht : t ∈ S) (ht' : t ∉ Z) (ht'' : t ∉ T)
    (hq : q ∉ Z) (hq' : q ∉ T) (h₀ : T.Nonempty)
    (hc : (crosses a b S Z).card ≤ 2) (hc' : (crosses a b S T).card ≤ 2)
    (hoff : ∀ e, a e ∈ T → b e ∈ S)
    (hd : ∀ v ∈ S, (Missing.inner a b S v).card ≤ 3)
    (hlast : (ports a b S t).card = 1)
    (hports : ∀ v ∈ S, v ≠ t → (ports a b S v).card ≤ if v = q then 1 else 0)
    (first : ∀ A D, Flip a b A D S → (∀ e, A e ∈ S → D e ∈ Z → A e ∈ Z) →
      ∀ f, Descends A D Z f → GateCan G A D Z ∅ f (4 * (Z.card : ℝ)))
    (second : ∀ A D, Flip a b A D S → (∃ e, outgoing A D T = {e}) →
      ∀ f, Descends A D T f → GateCan G A D T ∅ f (4 * (T.card : ℝ) - 2)) :
    GateCan G a b S ∅ rank (4 * (S.card : ℝ)) := by
  apply two_split_capacity hg ho hlevel hn hz hT hdis hs ht ht' ht'' hq hq' h₀ hc hc' hoff hlast _ first second
  intro v hv hvt
  exact Nat.add_le_add (hd v hv) (hports v hv hvt)

end Gap.Adaptive
