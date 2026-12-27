import Gap.Missing

/-! # A degree-two source outside the outgoing sites

The extra exterior edge at a degree-two outgoing site can be paired
with its internal successor. An internal predecessor supplies the other
side of the stem. The final site may have a protected exit.
-/

namespace Gap.Missing
open Finset Labelled Circle.Stem
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {G : SimpleGraph V} {a b A B : E → V} {S H : Finset V} {s t : V}

def ports (a b : E → V) (S : Finset V) (v : V) :=
  univ.filter (fun e => a e = v ∧ b e ∉ S)

omit [Fintype V] [DecidableEq E] [DecidableEq V] [Fintype E] in
theorem Flip.safe (hf : Flip a b A B S) {v : V} {Q : E → Bool} (h : Safe a b v Q) :
    Safe A B v Q := by
  obtain ⟨e,d,i,j,he,hd,hi,hj,hout⟩ := h
  have sym (k u) (h : Touch a b v k u) : Touch A B v k u := by
    specialize hf k
    unfold Touch at *
    grind
  refine ⟨e,d,i,j,he,hd,sym _ _ hi,sym _ _ hj,?_⟩
  intro T ht
  apply hout
  intro k ha hb
  specialize hf k
  specialize ht k
  grind

omit [Fintype V] in
theorem prepare_sites (hg : ∀ e, G.Adj (a e) (b e))
    (hn : Separation.Nonseparable (induced a b S))
    (hs : s ∈ S) (ht : t ∈ S) (hst : s ≠ t)
    (hsz : (inner a b S s).card = 2) (hzero : ports a b S s = ∅)
    (hd : ∀ v ∈ S, v ≠ t → (inner a b S v).card + (ports a b S v).card ≤ 3)
    (hlast : (ports a b S t).card ≤ 1)
    (heff : s ∉ H → Safe a b s (fun e => decide (e ∈ inner a b S s))) :
    ∃ (A B : E → V) (f : V → ℕ), Flip a b A B S ∧ Ready A B S (rootSet A t) H ∧
      (∀ e, A e ∈ S → B e ∈ S → f (B e) < f (A e)) ∧ exits A t = ports a b S t := by
  obtain ⟨A,B,f,hf,hdn,he,hnxt,hpr⟩ := rank_internal hg hn hs ht hst
  change exits A t = ports a b S t at he
  refine ⟨A,B,f,hf,?_,hdn,he⟩
  intro v hv
  by_cases hvt : v = t
  · subst v
    have hh : (exits A t).card ≤ 1 := by rwa [he]
    exact ⟨by by_cases hx : exits A t = ∅ <;> simp [rootSet,hx],by omega,by omega⟩
  obtain ⟨e,he',hbes⟩ := hnxt v hv hvt
  have hae : A e = v := (mem_filter.mp he').2
  have hn' : exits A v ≠ ∅ := ne_empty_iff_nonempty.mpr ⟨e,he'⟩
  have hsub : exits A v ⊆ inner a b S v ∪ ports a b S v := by
    intro k hk
    have ha : A k = v := (mem_filter.mp hk).2
    rw [← hf.inner_eq]
    by_cases hi : B k ∈ S
    · exact mem_union_left _ (mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,.inl ha⟩,ha.symm ▸ hv,hi⟩)
    · specialize hf k
      exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,by grind⟩)
  refine ⟨by simp [rootSet,hn']; split <;> simp [hvt],?_⟩
  by_cases hvs : v = s
  · rw [hvs] at hsub ⊢
    rw [hzero,union_empty] at hsub
    have hle := card_le_card hsub
    refine ⟨by omega,?_⟩
    intro hw
    have hmiss : s ∉ H := by intro hm; rw [ite_eq_left hm] at hw; omega
    have heq := eq_of_subset_of_card_le hsub (by omega)
    exact ⟨inner a b S s,hsz,heq.ge,hf.safe (heff hmiss)⟩
  obtain ⟨d,hd',hbd⟩ := hpr v hv hvt hvs
  have hda := (hf.host hg d).ne
  have had : A d ≠ v := by grind
  have hlt : (exits A v).card < (inner a b S v ∪ ports a b S v).card := by
    apply card_lt_card
    refine ⟨hsub,fun hs' => had (mem_filter.mp (hs' (mem_union_left _ ?_))).2⟩
    rwa [← hf.inner_eq]
  have hb := (card_union_le _ _).trans (hd v hv hvt)
  refine ⟨by omega,?_⟩
  intro hw
  have hi : B e ≠ v := hae ▸ (hf.host hg e).ne.symm
  have ht' : A d ∈ S := (mem_filter.mp hd').2.1
  refine ⟨exits A v,by omega,Subset.rfl,e,d,B e,A d,decide_eq_true he',
    decide_eq_false (fun hh => had (mem_filter.mp hh).2),.inl ⟨hae,rfl⟩,
    .inr ⟨hbd,rfl⟩,hf.bypass hn v hv _ hbes _ ht' hi had⟩

/-- With a missing source use H containing s. If an exterior bypass
certifies effectiveness at s, H can be empty. The number of outgoing
sites need not be restricted beyond the local degree conditions. -/
theorem source_off_sites (hg : ∀ e, G.Adj (a e) (b e)) (hb : noBridge a b)
    (hn : Separation.Nonseparable (induced a b S))
    (hs : s ∈ S) (ht : t ∈ S) (hst : s ≠ t)
    (hsz : (inner a b S s).card = 2) (hzero : ports a b S s = ∅)
    (hd : ∀ v ∈ S, v ≠ t → (inner a b S v).card + (ports a b S v).card ≤ 3)
    (hlast : (ports a b S t).card ≤ 1)
    (paid : E → Bool) (hH : H ⊆ S)
    (heff : s ∉ H → Safe a b s (fun e => decide (e ∈ inner a b S s))) :
    ∃ (A B : E → V) (P : V → Finset E) (F : Schedule G A B P S (rootSet A t) H)
        (I : Type) (_ : Fintype I) (p : I → ℝ) (C : I → E → Bool),
      Flip a b A B S ∧ F.paid = paid ∧
      (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧
      (∀ e, (∑ i, if C i e then p i else 0) = 2/3) ∧
      (∀ i v, Even ((inc a b v).filter (fun e => C i e)).card) ∧
      (∀ i, F.Realized (C i)) ∧
      (∑ i, p i * (3 * (length (F.matrix (C i)) + F.proxy (C i)))) ≤
        4 * (S.card : ℝ) + 2 * H.card - (if ports a b S t = ∅ then 4 else 0) := by
  obtain ⟨A,B,f,hf,hord,hdown,hend⟩ :=
    prepare_sites hg hn hs ht hst hsz hzero hd hlast heff
  have hr : rootSet A t ⊆ S := by unfold rootSet; split <;> simp [ht]
  obtain ⟨P,F,hlegal,hpaid⟩ := prepare hord hr hH paid (fun e _ _ => hf.host hg e) f hdown
  have hl (e) := (hf.host hg e).ne
  obtain ⟨I,inst,p,C,hp,hsum,hpar,hpair,hm⟩ := joint _ _ _ hl hlegal (hf.bridgeless hb)
  refine ⟨A,B,P,F,I,inst,p,C,hf,hpaid,hp,hsum,hm,?_,
    fun i => F.realize hl _ (hpar i) (hpair i),?_⟩
  · intro i v
    have hi : inc a b v = inc A B v := by
      ext e
      simp only [inc,mem_filter,mem_univ,true_and]
      specialize hf e
      grind
    rw [hi]
    exact hpar _ _
  · apply (F.expected p C hsum hm).trans
    rw [rootSet,hend]
    by_cases h : ports a b S t = ∅ <;> simp [h]

end
end Gap.Missing
