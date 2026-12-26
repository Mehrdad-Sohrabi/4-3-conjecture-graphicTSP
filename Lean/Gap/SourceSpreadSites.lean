import Gap.SourceSharedTour

/-! Locality of the bipolar gate rule. An internal change to one
member leaves the graph, ports and available gates of every disjoint
member intact. -/
noncomputable section
namespace Gap.Source.Spread
open Finset Labelled Accounts Missing Circle.Stem
open scoped Classical
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
   {a b : E → V} {S T H : Finset V} {rank : V → ℕ} {G : SimpleGraph V} {s t : V}

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
lemma safe_set {v : V} {Q : E → Bool} {R : Label a b S → Bool}
    (hs : Safe a b v Q) (hr : ∀ e, R (.inl e) = Q e) :
    Safe (start a b S) (stop a b S) v R := by
  obtain ⟨e,f,x,y,he,hf,ht,hu,ho⟩ := hs
  exact ⟨.inl e,.inl f,x,y,(hr e).trans he,(hr f).trans hf,ht,hu,
    fun U hU => ho U (fun d => hU (.inl d))⟩

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
lemma down (S : Finset V) (ho : Descends a b T rank) :
    Descends (start a b S) (stop a b S) T rank := fun d => ho (origin d)

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
lemma unchanged (S : Finset V) (hn : Separation.Nonseparable (induced a b T)) :
    Separation.Nonseparable (induced (start a b S) (stop a b S) T) := by
  have eq : Separation.graph (induced (start a b S) (stop a b S) T) =
      Separation.graph (induced a b T) := by
    ext i j
    constructor
    · rintro ⟨hne,e,he⟩
      exact ⟨hne,⟨origin e.val,e.property⟩,he⟩
    rintro ⟨hne,e,he⟩
    exact ⟨hne,⟨.inl e.val,e.property⟩,he⟩
  exact ⟨fun e => hn.loopless ⟨origin e.val,e.property⟩,by rw [eq];exact hn.connected,
    by rw [eq];exact hn.noCut⟩

omit [Fintype V] [DecidableEq E] in
lemma inside_card (hd : Disjoint T S) (v : V) :
    (Missing.inner (start a b S) (stop a b S) T v).card = (Missing.inner a b T v).card := by
  have hh : Missing.inner (start a b S) (stop a b S) T v =
      (Missing.inner a b T v).image Sum.inl := by
    ext d
    cases d with
    | inl e =>
      rw [Missing.inner,mem_filter,inc,mem_filter,Sum.inl_injective.mem_finset_image]
      simp only [Missing.inner,inc,mem_filter,mem_univ,true_and,start,stop,origin,Function.comp_apply,Sum.elim_inl,id_eq]
    | inr e =>
      have hn : a e.1.val ∉ T := fun h => disjoint_left.mp hd h e.1.property.1
      rw [Missing.inner,mem_filter]
      simp [start,origin,hn]
  rw [hh,card_image_of_injective _ Sum.inl_injective]

omit [Fintype V] [DecidableEq E] in
lemma ports_card (hd : Disjoint T S) {v : V} (hv : v ∈ T) :
    (ports (start a b S) (stop a b S) T v).card = (ports a b T v).card := by
  have hh : ports (start a b S) (stop a b S) T v = (ports a b T v).image Sum.inl := by
    ext d
    cases d with
    | inl e =>
      rw [ports,mem_filter,Sum.inl_injective.mem_finset_image]
      simp [ports,start,stop,origin]
    | inr e =>
      have hn : a e.1.val ≠ v := fun h => disjoint_left.mp hd hv (h ▸ e.1.property.1)
      rw [ports,mem_filter]
      simp [start,origin,hn]
  rw [hh,card_image_of_injective _ Sum.inl_injective]

lemma sites (hd : Disjoint T S)
    (hg : ∀ e, G.Adj (a e) (b e)) (ho : Descends a b T rank)
    (hn : Separation.Nonseparable (induced a b T))
    (hs : s ∈ T) (ht : t ∈ T) (hst : s ≠ t) (hH : H ⊆ T)
    (hdeg : ∀ v ∈ T, (Missing.inner a b T v).card ≤ 3)
    (hsz : ports a b T s = ∅)
    (hsource : s ∉ H → (Missing.inner a b T s).card = 2 ∧ Active a b T s)
    (hwide : ∀ v ∈ T, v ≠ t → (ports a b T v).card ≤ 1 ∧
      (v ∉ H → (Missing.inner a b T v).card + (ports a b T v).card ≤ 3))
    (hlast : (ports a b T t).card ≤ 2)
    (hend : (ports a b T t).card = 2 → t ∈ H ∨ Safe a b t (fun e => decide (e ∈ ports a b T t))) :
    let R := if ports a b T t = ∅ then {t} else (∅ : Finset V)
    GateCan G (start a b S) (stop a b S) T R rank (4 * (T.card : ℝ) + 2 * H.card - 4 * R.card) := by
  have eq : ports (start a b S) (stop a b S) T t = ∅ ↔ ports a b T t = ∅ := by
    rw [← card_eq_zero,ports_card hd ht,card_eq_zero]
  simp only [← eq]
  apply Can.gate
  apply Accounts.sites (a:=start a b S) (b:=stop a b S) (fun d => hg (origin d)) (down S ho) (unchanged S hn) hs ht hst hH
  · exact fun v hv => (inside_card hd _).le.trans (hdeg _ hv)
  · rw [← card_eq_zero,ports_card hd hs,hsz,card_empty]
  · intro h
    refine ⟨(inside_card hd _).trans (hsource h).1,safe_set (hsource h).2 ?_⟩
    intro e
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,decide_eq_true_eq,Missing.inner,mem_filter,inc,mem_filter,Missing.inner,mem_filter,inc,mem_filter]
    simp [start,stop,origin]
  · intro v hv h
    rw [inside_card hd,ports_card hd hv]
    exact hwide _ hv h
  · rwa [ports_card hd ht]
  intro hh
  rw [ports_card hd ht] at hh
  refine (hend hh).imp_right (fun h => safe_set h ?_)
  intro e
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,decide_eq_true_eq,ports,mem_filter,ports,mem_filter]
  simp [start,stop,origin]

end Gap.Source.Spread
