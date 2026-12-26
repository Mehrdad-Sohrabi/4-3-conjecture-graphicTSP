import Gap.EarMixed

/-! # Physical prices and orientations on mixed ears -/
noncomputable section
namespace Gap.Ear.Wiring
open Finset Links Labelled Accounts Contraction
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {C : Cover G} (X : Wiring C.packing G)
  {K A U : Finset C.Piece} {side : Edge C.packing G → Bool} {B : Finset (Edge C.packing G)}
  {prev : Requests C.Piece (Edge C.packing G)}

def Classified (U : Finset C.Piece) :=
  X.Paid (U.filter C.Ordinary) ∧ ∀ k ∈ U, ¬ C.Ordinary k →
    X.Down k ∧ 1 ≤ (X.outs k).card ∧ (X.outs k).card ≤ 2

lemma ranked_classified (hr : Ranked C.mixed X.labels K side X.rank U B)
    (hc : X.Control U B) (ht : ∀ i ∈ U, ∀ j ∉ A, X.rank j < X.rank i)
    (hk : Private (Separation.graph (Ear.host C.packing G)) Aᶜ K) : X.Classified U := by
  let S := univ.filter C.Ordinary
  have h := X.ordinary_rules_on (S:=S) (fun _ hm => (mem_filter.mp hm).2)
  have mem (k) (hk : C.Ordinary k) : k ∈ S := mem_filter.mpr ⟨mem_univ _,hk⟩
  cases hr with
  | @one D q L hs hd =>
    obtain ⟨hdown,h₁,h₂,e,d,he,hd,hout⟩ := X.classify L hc hd
    constructor
    · apply X.paid_of
      intro k hm
      obtain ⟨hm,ho⟩ := mem_filter.mp hm
      by_cases hn : k = q.val
      · subst k
        apply h.center _ (mem _ ho) e d (hdown _ hm) hout
        unfold PairAt
        rw [he,hd]
        rw [C.mixed_ordinary ho] at hs
        exact hs
      exact h.arm _ (mem _ ho) (hdown _ hm) (h₁ _ hm hn)
    intro k hm _
    refine ⟨hdown _ hm,?_⟩
    by_cases hn : k = q.val
    · rw [hn,h₂];omega
    rw [h₁ _ hm hn];omega
  | @two D q L i hq hi hu hn hh hd =>
    obtain ⟨hdown,h₁,h₂,_⟩ := X.classify L hc hd
    have hq' := C.mixed_three hq
    have hh' := C.mixed_three hh
    rw [C.mixed_ordinary hq'] at hq
    rw [C.mixed_ordinary hh'] at hh
    constructor
    · refine X.paid_join (U:={q.val,L.head i}) (X.paid_twin hn.symm
        (h.late _ (mem _ hq') hq (hdown _ L.center) h₂)
        (h.early _ (mem _ hh') hh (hdown _ hu) (h₁ _ hu hn))) ?_
        (insert_subset (mem_filter.mpr ⟨L.center,hq'⟩)
          (singleton_subset_iff.mpr (mem_filter.mpr ⟨hu,hh'⟩)))
      apply X.paid_of
      intro k hm
      obtain ⟨hm,hne⟩ := mem_sdiff.mp hm
      obtain ⟨hm,ho⟩ := mem_filter.mp hm
      exact h.arm _ (mem _ ho) (hdown _ hm) (h₁ _ hm fun he => hne (mem_insert.mpr (.inl he)))
    intro k hm ho
    refine ⟨hdown _ hm,?_⟩
    rw [h₁ _ hm (fun he => ho (he.symm ▸ hq'))];omega
  | @three k B he hh hf ha =>
    subst K
    obtain ⟨hdown,h₃⟩ := X.triple hc ht hk hf
    have ho := C.mixed_three hh
    rw [C.mixed_ordinary ho] at hh hf ha
    constructor
    · apply X.paid_of
      intro x hx
      rw [mem_singleton.mp (mem_filter.mp hx).1]
      apply h.spokes _ (mem _ ho) hh hdown (X.only_out ht hk) h₃
      obtain ⟨p,a,c,hp,hc,hn,he⟩ := card_eq_three.mp hf.2.1
      exact ⟨p,a,c,hp,hc,hn,ha _ (by rw [he];simp),ha _ (by rw [he];simp),ha _ (by rw [he];simp)⟩
    intro x hx hn
    exact (hn ((mem_singleton.mp hx).symm ▸ ho)).elim

lemma classified_join (h : X.Classified U) (g : X.Classified (A \ U)) (hu : U ⊆ A) :
    X.Classified A := by
  constructor
  · have he : (A \ U).filter C.Ordinary = A.filter C.Ordinary \ U.filter C.Ordinary := by
      ext x
      simp only [mem_filter,mem_sdiff]
      tauto
    have hp := g.1
    rw [he] at hp
    exact X.paid_join h.1 hp (filter_subset_filter _ hu)
  intro k hk ho
  by_cases hm : k ∈ U
  · exact h.2 _ hm ho
  exact g.2 _ (mem_sdiff.mpr ⟨hk,hm⟩) ho

theorem timed_classified (ht : Timed C.mixed X.labels X.rank A prev B)
    (hc : X.Control A B) : X.Classified A := by
  induction ht with
  | done => exact ⟨X.paid_of (by simp),by simp⟩
  | @next T K U B J old new hk hs hr he _ ht ih =>
    change X.Control T (freshUnion B J) at hc
    rw [freshUnion_eq] at hc
    obtain ⟨h₁,h₂⟩ := X.control_step hc hk hs ht
    exact X.classified_join (X.ranked_classified hr h₁ he hk) (ih h₂) (hs.sub.trans hk.sub_compl)

end Gap.Ear.Wiring
