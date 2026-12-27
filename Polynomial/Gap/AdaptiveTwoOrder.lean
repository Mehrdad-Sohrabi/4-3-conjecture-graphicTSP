import Gap.AccountsReduction

/-! Ordered vertices outside two disjoint shores. The second outlet
can have three exits and is charged two units for the extra edge. -/

noncomputable section
namespace Gap.Adaptive
open Finset Labelled Missing Assembly Accounts Circle.Stem
open scoped Classical
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : SimpleGraph V} {a b A D : E → V} {rank g : V → ℕ} {S Z T U : Finset V}
  {s t q u : V}

omit [Fintype V] in
theorem outside_ready_capacity (hg : ∀ e, G.Adj (a e) (b e))
    (hn : Separation.Nonseparable (induced a b S))
    (hf : Flip a b A D S) (he : exits A t = ports a b S t)
    (hnxt : ∀ v ∈ S, v ≠ t → ∃ e ∈ exits A v, D e ∈ S)
    (hpr : ∀ v ∈ S, v ≠ t → v ≠ s → ∃ e ∈ Missing.inner A D S v, D e = v)
    (hlast : (ports a b S t).card = 1)
    (hports : ∀ v ∈ S, v ≠ t → (Missing.inner a b S v).card + (ports a b S v).card ≤
      3 + if v = q then 1 else 0)
    (hs : s ∉ U) (hu : U ⊆ S) :
    Ready A D U ∅ (U ∩ {q}) := by
  intro v hv'
  have hv := hu hv'
  by_cases hvt : v = t
  · subst v
    have hh : (exits A t).card = 1 := by rwa [he]
    have hn0 := card_ne_zero.mp (by omega : (exits A t).card ≠ 0)
    simp [hn0,hh]; omega
  obtain ⟨e,he',hbes⟩ := hnxt v hv hvt
  have hae : A e = v := (mem_filter.mp he').2
  have hn' : exits A v ≠ ∅ := ne_empty_iff_nonempty.mpr ⟨e,he'⟩
  have hsub : exits A v ⊆ Missing.inner a b S v ∪ ports a b S v := by
    intro k hk
    have ha : A k = v := (mem_filter.mp hk).2
    rw [← hf.inner_eq]
    by_cases hi : D k ∈ S
    · exact mem_union_left _ (mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,.inl ha⟩,ha.symm ▸ hv,hi⟩)
    · specialize hf k
      exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,by grind⟩)
  refine ⟨by simp [hn'],?_⟩
  obtain ⟨d,hd',hbd⟩ := hpr v hv hvt (ne_of_mem_of_not_mem hv' hs)
  have hda := (hf.host hg d).ne
  have had : A d ≠ v := by grind
  have hlt : (exits A v).card < (Missing.inner a b S v ∪ ports a b S v).card := by
    apply card_lt_card
    refine ⟨hsub,fun hs' => had (mem_filter.mp (hs' (mem_union_left _ ?_))).2⟩
    rwa [← hf.inner_eq]
  have hb := (card_union_le _ _).trans (hports v hv hvt)
  simp only [mem_inter,hv',true_and,mem_singleton]
  refine ⟨by omega,?_⟩
  intro hw
  have h₂ : 2 ≤ (exits A v).card := by omega
  obtain ⟨f,hf'⟩ := card_pos.mp (show 0 < ((exits A v).erase e).card by
    rw [card_erase_of_mem he']; omega)
  obtain ⟨hne,hm⟩ := mem_erase.mp hf'
  have hi : D e ≠ v := hae ▸ (hf.host hg e).ne.symm
  have ht' : A d ∈ S := (mem_filter.mp hd').2.1
  have h₁ : d ∉ exits A v := fun h => had (mem_filter.mp h).2
  have ht : ({e,f} : Finset E) ⊆ exits A v :=
    insert_subset he' (singleton_subset_iff.mpr hm)
  exact ⟨{e,f},by simp [hne.symm],ht,e,d,D e,A d,by simp,
    decide_eq_false (fun hh => h₁ (ht hh)),.inl ⟨hae,rfl⟩,
    .inr ⟨hbd,rfl⟩,hf.bypass hn v hv _ hbes _ ht' hi had⟩

/- At a noninitial, nonfinal two-edge shore, exactly one edge
leaves. Its tail has minimum rank in the shore. -/
omit [Fintype V] in
theorem middle_shore (hf : Flip a b A D S)
    (hdown : ∀ e, A e ∈ S → D e ∈ S → g (D e) < g (A e))
    (hnxt : ∀ v ∈ S, v ≠ t → ∃ e ∈ exits A v, D e ∈ S)
    (hpr : ∀ v ∈ S, v ≠ t → v ≠ s → ∃ e ∈ Missing.inner A D S v, D e = v)
    (hT : T ⊆ S) (hs : s ∉ T) (ht : t ∉ T)
    (hc : (crosses a b S T).card ≤ 2) (hoff : ∀ e, a e ∈ T → b e ∈ S)
    (hu : u ∈ T) (hmin : ∀ v ∈ T, g u ≤ g v) :
    ∃ e, outgoing A D T = {e} ∧ A e = u ∧ D e ∈ S := by
  obtain ⟨e,he,he'⟩ := hnxt u (hT hu) (ne_of_mem_of_not_mem hu ht)
  have heq : A e = u := (mem_filter.mp he).2
  have hae : A e ∈ T := heq.symm ▸ hu
  have hne : D e ∉ T := by
    have h := hdown e (hT hae) he'
    rw [heq] at h
    exact fun h' => h.not_ge (hmin _ h')
  obtain ⟨w,hw,hmax⟩ := exists_max_image T g ⟨_,hu⟩
  obtain ⟨d,hd,hd'⟩ := hpr _ (hT hw) (ne_of_mem_of_not_mem hw ht) (ne_of_mem_of_not_mem hw hs)
  obtain ⟨_,hd₁,hd₂⟩ := mem_filter.mp hd
  have hwd : D d ∈ T := hd'.symm ▸ hw
  have hnd : A d ∉ T := by
    have h := hdown d hd₁ hd₂
    rw [hd'] at h
    exact fun h' => h.not_ge (hmax _ h')
  have hed : e ≠ d := fun h => hnd (h ▸ hae)
  rw [← cross_flip hf] at hc
  have hsub : ({e,d} : Finset E) ⊆ crosses A D S T :=
    insert_subset (mem_filter.mpr ⟨mem_univ _,hT hae,he',by tauto⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _,hd₁,hd₂,by tauto⟩))
  have hcut := (eq_of_subset_of_card_le hsub (by simpa [hed] using hc)).symm
  refine ⟨e,?_,heq,he'⟩
  apply Subset.antisymm _ (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _,hae,hne⟩))
  intro f hf'
  obtain ⟨_,hf₁,hf₂⟩ := mem_filter.mp hf'
  have hy : D f ∈ S := by specialize hf f; specialize hoff f; grind
  have hm : f ∈ crosses A D S T := mem_filter.mpr ⟨mem_univ _,hT hf₁,hy,by tauto⟩
  rw [hcut,mem_insert,mem_singleton] at hm
  exact mem_singleton.mpr (hm.resolve_right fun h => hnd (h ▸ hf₁))

omit [Fintype V] in
theorem outside_ready (hg : ∀ e, G.Adj (a e) (b e))
    (hn : Separation.Nonseparable (induced a b S))
    (hf : Flip a b A D S) (he : exits A t = ports a b S t)
    (hnxt : ∀ v ∈ S, v ≠ t → ∃ e ∈ exits A v, D e ∈ S)
    (hpr : ∀ v ∈ S, v ≠ t → v ≠ s → ∃ e ∈ Missing.inner A D S v, D e = v)
    (hd : ∀ v ∈ S, (Missing.inner a b S v).card ≤ 3)
    (hlast : (ports a b S t).card = 1)
    (hports : ∀ v ∈ S, v ≠ t → (ports a b S v).card ≤ if v = q then 1 else 0)
    (hs : s ∉ U) (hu : U ⊆ S) :
    Ready A D U ∅ (U ∩ {q}) := by
  apply outside_ready_capacity hg hn hf he hnxt hpr hlast _ hs hu
  intro v hv hvt
  exact Nat.add_le_add (hd v hv) (hports v hv hvt)

end Gap.Adaptive
