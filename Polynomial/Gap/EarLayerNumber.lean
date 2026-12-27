import Gap.EarLayerCompose

/-! # Common numbering after all block links and later requests are fixed -/
noncomputable section
namespace Gap.Ear.Layer
open Finset Links Separation Labelled
open scoped Classical
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] {L : Ends V E}
  {K T H U D : Finset V} {side : E → Bool} {F J B : Finset E}
  {R : Rims L} {old new : Requests V E} {q : ↥D} {A : V → Prop}
  {M : SimpleGraph V} {f : V → V}

inductive Ordered (M : SimpleGraph V) (A : V → Prop) (R : Rims L) (F : Finset E) (r : V → ℕ) : Finset V → Requests V E → Finset E → Prop
  | done (old : Requests V E) : Ordered M A R F r ∅ old ∅
  | next {T K U : Finset V} {B J : Finset E} {old new : Requests V E}
      (component : Private (graph L) Tᶜ K)
      (first : Stage M A R K U B old new)
      (price : Sorted M A R F K (old K) r U B)
      (earlier : ∀ i ∈ U, ∀ j ∉ T, r j < r i)
      (disjoint : Disjoint B J)
      (rest : Ordered M A R F r (T \ U) new J) : Ordered M A R F r T old (B ∪ J)

theorem Run.numbering (h : Run M A R T old J) (hl : ∀ e, L.a e ≠ L.b e)
    (hp : Prior L T F) (hsub : J ⊆ F) (init : V → ℕ) :
    ∃ r : V → ℕ, (∀ i ∉ T, r i = init i) ∧ Ordered M A R F r T old J := by
  induction h generalizing init with
  | done => exact ⟨init,fun _ _ => rfl,.done _⟩
  | @next T K U B J old new hk hs h ih =>
    have hb := subset_union_left.trans hsub
    have hj := subset_union_right.trans hsub
    obtain ⟨g,hg⟩ := prepare hl hk hs hp h hb hj
    let m := univ.sup init + 1
    let f (i) := if i ∈ U then m + g i else init i
    obtain ⟨r,hr,ht⟩ := ih (advance hp hk hs hb) hj f
    have hi (i) (h : i ∉ T) : r i = init i := by
      rw [hr _ (by simp [h])]
      exact ite_eq_right (mt (fun hm => hk.sub_compl (hs.sub hm)) h)
    have hu (i) (h : i ∈ U) : r i = m + g i := by
      rw [hr _ (by simp [h])]
      exact ite_eq_left h
    have prior (i) (h : i ∈ U) (j) (hj : j ∉ T) : r j < r i := by
      rw [hu _ h,hi _ hj]
      have hj' : init j ≤ univ.sup init := le_sup (s:=univ) (f:=init) (mem_univ j)
      unfold m
      omega
    refine ⟨r,hi,.next hk hs (hg r ?_ prior) prior (Run.disjoint hk hs h) ht⟩
    · intro i h j hj
      simp [hu i h,hu j hj]

variable {r : V → ℕ}

lemma Ordered.above (h : Ordered M A R F r T old J) :
    ∀ i ∈ T, ∀ j ∉ T, r j < r i := by
  induction h with
  | done => simp
  | @next T K U B J old new hk hs hp he hd rest ih =>
    intro i hi j hj
    by_cases hu : i ∈ U
    · exact he _ hu _ hj
    exact ih _ (mem_sdiff.mpr ⟨hi,hu⟩) _ (by simp [hj])

lemma Ordered.run (h : Ordered M A R F r T old J) : Run M A R T old J := by
  induction h with
  | done => exact .done _
  | next hk hs _ _ _ _ ih => exact .next hk hs ih

end Gap.Ear.Layer
