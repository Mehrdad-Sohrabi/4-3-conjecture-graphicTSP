import Gap.AccountsNarrow

/-! # No cut vertex inside a subcubic shore without a bridge -/
namespace Gap.Accounts
open Finset Labelled Missing Assembly Circle.Stem
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : SimpleGraph V} {a b : E → V} {rank : V → ℕ} {S R H : Finset V}
  {s t : V}

variable {Z U T : Finset V}


omit [Fintype V] [DecidableEq E] in
lemma Sturdy.connected (h : Sturdy a b Z) (hl : ∀ e, a e ≠ b e) (hne : Z.Nonempty) :
    (Separation.graph (induced a b Z)).Connected := by
  let G := Separation.graph (induced a b Z)
  have hi : Nonempty ↥Z := by obtain ⟨v,hv⟩ := hne; exact ⟨⟨v,hv⟩⟩
  refine ⟨?_⟩
  intro i j
  by_contra hh
  let U := Z.filter fun v => ∃ hv : v ∈ Z, G.Reachable i ⟨v,hv⟩
  have hm (v : ↥Z) : v.val ∈ U ↔ G.Reachable i v :=
    ⟨fun hv => by obtain ⟨_,hv⟩ := (mem_filter.mp hv).2; exact hv,
      fun hv => mem_filter.mpr ⟨v.property,v.property,hv⟩⟩
  have hs : U ⊂ Z := ⟨filter_subset _ _,fun hs => hh ((hm j).mp (hs j.property))⟩
  obtain ⟨e,he⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2)
    (h U hs ⟨_,(hm i).mpr (.refl _)⟩))
  obtain ⟨_,ha,hb,he⟩ := mem_filter.mp he
  have hx : G.Adj ⟨a e,ha⟩ ⟨b e,hb⟩ :=
    ⟨fun he => hl e (congrArg Subtype.val he),⟨e,ha,hb⟩,.inl ⟨rfl,rfl⟩⟩
  have hj : a e ∈ U ↔ b e ∈ U := (hm ⟨_,ha⟩).trans (Iff.trans
    ⟨fun h => h.trans hx.reachable,fun h => h.trans hx.symm.reachable⟩ (hm ⟨_,hb⟩).symm)
  tauto

omit [Fintype V] in
lemma Sturdy.no_cut (h : Sturdy a b Z) (hd : ∀ v ∈ Z, (Missing.inner a b Z v).card ≤ 3)
    {r : V} (hr : r ∈ Z) (hu : U ⊆ Z) (hu' : r ∉ U) (hu₁ : U.Nonempty)
    (ht : T ⊆ Z) (ht' : r ∉ T) (ht₁ : T.Nonempty)
    (hsep : ∀ v ∈ Z, v ≠ r → (v ∈ U ↔ v ∉ T))
    (he : ∀ e, a e ∈ Z → b e ∈ Z → a e ≠ r → b e ≠ r → (a e ∈ U ↔ b e ∈ U)) : False := by
  have hu₂ := h U ⟨hu,fun h => hu' (h hr)⟩ hu₁
  have ht₂ := h T ⟨ht,fun h => ht' (h hr)⟩ ht₁
  have hsub : crosses a b Z U ∪ crosses a b Z T ⊆ Missing.inner a b Z r := by
    intro e hh
    simp only [mem_union,crosses,mem_filter,mem_univ,true_and,Missing.inner,inc] at hh ⊢
    specialize he e
    have hx := hsep (a e)
    have hy := hsep (b e)
    grind
  have hdis : Disjoint (crosses a b Z U) (crosses a b Z T) := by
    apply disjoint_left.mpr
    intro e hx hy
    simp only [crosses,mem_filter,mem_univ,true_and] at hx hy
    specialize he e
    have hx' := hsep (a e)
    have hy' := hsep (b e)
    by_cases ha : a e = r <;> by_cases hb : b e = r <;> grind
  have hh := (card_le_card hsub).trans (hd r hr)
  rw [card_union_of_disjoint hdis] at hh
  omega

omit [Fintype V] in
theorem Sturdy.nonseparable (h : Sturdy a b Z) (hl : ∀ e, a e ≠ b e) (hne : Z.Nonempty)
    (hd : ∀ v ∈ Z, (Missing.inner a b Z v).card ≤ 3) :
    Separation.Nonseparable (induced a b Z) := by
  refine ⟨fun e he => hl e.val (congrArg Subtype.val he),h.connected hl hne,Separation.two_iff.mpr ?_⟩
  intro r c hc
  suffices step : ∀ i j : ↥Z, i ≠ r → j ≠ r → c i → c j from
    fun i j hi hj => ⟨step i j hi hj,step j i hj hi⟩
  intro i j hi hj hci
  by_contra hcj
  let U := Z.filter fun v => v ≠ r.val ∧ ∃ hv : v ∈ Z, c ⟨v,hv⟩
  let T := (Z \ U).erase r.val
  have hm (v : ↥Z) (hv : v.val ≠ r.val) : v.val ∈ U ↔ c v :=
    ⟨fun h => by obtain ⟨_,h⟩ := (mem_filter.mp h).2.2; exact h,
      fun h => mem_filter.mpr ⟨v.property,hv,v.property,h⟩⟩
  have hi' : i.val ≠ r.val := fun hh => hi (Subtype.ext hh)
  have hj' : j.val ≠ r.val := fun hh => hj (Subtype.ext hh)
  refine h.no_cut hd r.property (U:=U) (filter_subset _ _) (by simp [U])
    ⟨_,(hm i hi').mpr hci⟩ (T:=T) ((erase_subset _ _).trans sdiff_subset)
    (notMem_erase _ _) ⟨_,mem_erase.mpr ⟨hj',mem_sdiff.mpr ⟨j.property,mt (hm j hj').mp hcj⟩⟩⟩
    (fun v hv hn => by simp only [T,mem_erase,mem_sdiff]; tauto) ?_
  intro e ha hb ha' hb'
  exact (hm ⟨_,ha⟩ ha').trans ((hc ⟨e,ha,hb⟩ (fun he => ha' (congrArg Subtype.val he))
    (fun he => hb' (congrArg Subtype.val he))).trans (hm ⟨_,hb⟩ hb').symm)

end
end Gap.Accounts
