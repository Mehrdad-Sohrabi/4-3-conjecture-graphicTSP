import Gap.EarRoot

/-! # Tours with one unrestricted member -/
noncomputable section
namespace Gap.Cover
open Finset Ear Links Labelled Accounts Contraction
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (C : Cover G)

/-- No degree or shape conditions on the root. -/
theorem root_system (hg : TwoConnected G) (hn : 3 ≤ Fintype.card V)
    (k : C.Piece) (ho : ∀ j, j ≠ k → C.Ordinary j)
    (ask : Requests C.Piece (Edge C.packing G)) :
    ∃ X : Wiring C.packing G, X.Paid ({k}ᶜ) ∧ X.outs k = ∅ ∧
      Attachment C.coordinates ({k}ᶜ) ∅ X.labels ask := by
  have h : Earlier C.exterior ({k}ᶜ) ∅ := by
    refine ⟨⟨k,by simp⟩,by simp,?_,?_⟩
    · intro c hc i hi j hj
      simp only [mem_compl,not_not,mem_singleton] at hi hj
      rw [hi,hj]
    intro _ e
    exact (notMem_empty _ e.property).elim
  obtain ⟨X,B,hB,he,hx⟩ := C.extend_ordinary hg hn _ (fun k hk => ho k (by simpa using hk))
    _ h ask (fun _ => 0)
  rw [empty_union] at he
  refine ⟨X,hx.paid,?_,by rw [he];exact hB⟩
  apply eq_empty_iff_forall_notMem.mpr
  intro e hh
  obtain ⟨d,_,hd,_⟩ := hx.outside X k (by simp) _ hh
  exact notMem_empty _ hd

/-- Arbitrarily many ordinary members and one arbitrary root. The source
    costs at most two in tripled prices. A plain root costs zero extra. -/
theorem one_root_tour (hg : TwoConnected G) (hn : 3 ≤ Fintype.card V)
    (k : C.Piece) (ho : ∀ j, j ≠ k → C.Ordinary j) :
    ∃ t, Tour G t ∧ 3 * length t ≤ 4 * ((Fintype.card V : ℝ) - 1) +
      (if Contraction.Plain k ∨ C.Ordinary k then 0 else 2) := by
  obtain ⟨X,hx,he,_⟩ := C.root_system hg hn k ho (fun _ _ => false)
  obtain ⟨v,hv⟩ := Contraction.onto C.packing k
  apply X.root_completion k hx v
  split
  · rw [add_zero]
    rename_i h
    rcases h with h|h
    · exact X.plain_root k he h _ (mem_fiber.mpr hv)
    exact X.root k h he _ (mem_fiber.mpr hv)
  rename_i h
  exact X.nonplain_root k C.subcubic he (fun hh => h (.inl hh)) _ (mem_fiber.mpr hv)

theorem one_root_lp (hg : TwoConnected G) (hn : 3 ≤ Fintype.card V)
    (k : C.Piece) (ho : ∀ j, j ≠ k → C.Ordinary j)
    {x : V → V → ℝ} (hd : (C.defect : ℝ) ≤ 2 * (cost x - Fintype.card V)) :
    ∃ t, Tour G t ∧ 3 * length t ≤ 4 * cost x - 2 := by
  obtain ⟨t,ht,hh⟩ := C.one_root_tour hg hn k ho
  have h : 0 ≤ (C.defect : ℝ) := by positivity
  exact ⟨t,ht,by split at hh <;> linarith⟩

end Gap.Cover
