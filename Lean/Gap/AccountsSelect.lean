import Gap.AccountsCross

/-! # All geometric data at the two physical ends of a minimal shore -/
namespace Gap.Accounts
open Finset Labelled Missing Assembly Circle.Stem
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : SimpleGraph V} {a b : E → V} {rank : V → ℕ} {S R H : Finset V}
  {s t : V}

variable {Z U T : Finset V}


omit [Fintype V] in
lemma Narrow.ends (h : Narrow a b S Z) (hs : Sturdy a b S) (hl : ∀ e, a e ≠ b e)
    (hd : ∀ v ∈ S, (Missing.inner a b S v).card ≤ 3) :
    ∃ (x y : ↥Z) (e d : E), crosses a b S Z = {e,d} ∧ OuterSite a b Z e x.val ∧
      OuterSite a b Z d y.val ∧ x ≠ y ∧ (Missing.inner a b Z x.val).card = 2 ∧
      (Missing.inner a b Z y.val).card = 2 ∧
      (∀ v ∈ Z, v ≠ x.val → v ≠ y.val → Missing.inner a b Z v = Missing.inner a b S v) := by
  obtain ⟨e,d,hne,heq⟩ := card_eq_two.mp h.size
  have he : e ∈ crosses a b S Z := by rw [heq]; simp
  have hd' : d ∈ crosses a b S Z := by rw [heq]; simp
  obtain ⟨x,hx,hx',hx₁⟩ := h.site hs hl hd he
  obtain ⟨y,hy,hy',hy₁⟩ := h.site hs hl hd hd'
  refine ⟨x,y,e,d,heq,hx,hy,?_,hx',hy',?_⟩
  · rintro rfl
    rw [hx₁] at hy₁
    have hm := hy₁ ▸ (mem_insert_self e (Missing.inner a b Z x.val))
    have hp := (mem_insert.mp hm).resolve_left hne
    obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hp
    exact ((mem_filter.mp he).2.2.2.mp h₁) h₂
  intro v hv hvx hvy
  ext f
  have hu := @h.sub.1 (a f)
  have hw := @h.sub.1 (b f)
  have hh : (a f ∈ S ∧ b f ∈ S ∧ (a f ∈ Z ↔ b f ∉ Z)) → f = e ∨ f = d := by
    intro hf
    have : f ∈ crosses a b S Z := mem_filter.mpr ⟨mem_univ _,hf⟩
    simpa [heq] using this
  simp only [Missing.inner,inc,mem_filter,mem_univ,true_and]
  unfold OuterSite at hx hy
  grind

omit [Fintype V] [DecidableEq E] in
lemma inner_mono (a b : E → V) (hz : Z ⊆ S) (v : V) :
    Missing.inner a b Z v ⊆ Missing.inner a b S v := by
  intro e he
  obtain ⟨h,ha,hb⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨h,hz ha,hz hb⟩

omit [Fintype V] in
lemma Narrow.inside (h : Narrow a b S Z) (hs : Sturdy a b S) (hl : ∀ e, a e ≠ b e)
    (hd : ∀ v ∈ S, (Missing.inner a b S v).card ≤ 3) :
    Separation.Nonseparable (induced a b Z) := by
  obtain ⟨v,hv,_⟩ := h.branch
  exact (h.sturdy hs).nonseparable hl ⟨v,hv⟩ (fun w hw =>
    (card_le_card (inner_mono a b h.sub.1 w)).trans (hd w (h.sub.1 hw)))

end
end Gap.Accounts
