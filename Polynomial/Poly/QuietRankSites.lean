import Poly.RedRunStageOrder
import Poly.TrimExit

namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Gap.Links Gap.Labelled Gap.Circle.Stem Gap.Slots Poly.Weave
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
  {X : Wiring C.packing G} {w : Solution} {r k : C.Piece}
  {p q c x : ↥(fiber k)} {s : Trio}

section
variable {E : Type} [Fintype E] [DecidableEq E]
    {a b A B : E → Fin n} {S : Finset (Fin n)} {u : Fin n} {T : Finset E}
    {P : Fin n → Finset E}

theorem stage_ports (hf : Flip a b A B S) (u : Fin n) :
    Missing.ports a b S u ⊆ exits A u := by
  intro e he
  obtain ⟨_,ha,hb⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨mem_univ _,((hf e).resolve_right (fun h => hb h.2.2.2)).1.trans ha⟩

theorem stage_two (hp : Mandate.Best a b u T (P u)) (ht : T.card ≤ 2)
    (hs : T.card = 2 → Safe a b u (fun e => decide (e ∈ T))) :
    Mandate.units T (P u) ≤ 2 := by
  by_cases hc : T.card = 2
  · have hh := hp.finds ⟨T,hc,Subset.rfl,hs hc⟩
    simp [Mandate.units,hh,hc]
  unfold Mandate.units
  split <;> omega

theorem stage_three (hf : Flip a b A B S)
    (hl : ∀ e, a e ≠ b e) (hn : Separation.Nonseparable (induced a b S))
    (hu : u ∈ S) (hsub : exits A u ⊆ Missing.inner a b S u)
    (hd : (Missing.inner a b S u).card ≤ 3)
    (hp : Mandate.Best a b u (exits A u) (P u)) :
    Mandate.units (exits A u) (P u) ≤ 3 := by
  have hle := (card_le_card hsub).trans hd
  by_cases he : (exits A u).card = 3
  · obtain ⟨T,ht,h₂⟩ := exists_subset_card_eq (s:=exits A u) (n:=2) (by omega)
    have hlt : T ⊂ Missing.inner A B S u := by
      rw [hf.inner_eq]
      exact ⟨ht.trans hsub,fun h => by have := card_le_card (hsub.trans h);omega⟩
    have hloop (e) : A e ≠ B e := by have := hl e; specialize hf e; grind
    have hpair := internal_pair hloop (hf.bypass hn) hu h₂ ht hlt
    have hf' : Flip A B a b S := by intro e; specialize hf e; grind
    have hpos := hp.finds ⟨T,h₂,ht,hf'.safe hpair.2.2⟩
    simp [Mandate.units,hpos,he]
  unfold Mandate.units
  split <;> omega

theorem stage_proper (hf : Flip a b A B S)
    (hl : ∀ e, a e ≠ b e) (hn : Separation.Nonseparable (induced a b S))
    (hu : u ∈ S) (hc : (exits A u).card ≤ 2)
    (ht : ((exits A u).filter fun e => B e ∈ S) ⊂ Missing.inner A B S u)
    (ho : (Missing.ports a b S u).card ≤ 1)
    (hp : Mandate.Best a b u (exits A u) (P u)) :
    Mandate.units (exits A u) (P u) ≤ 2 := by
  have hloop (e) : A e ≠ B e := by have := hl e; specialize hf e; grind
  apply stage_two hp hc
  intro h₂
  have hne : ¬ exits A u ⊆ Missing.ports a b S u := by
    intro h
    have := card_le_card h
    omega
  obtain ⟨e,he,ho'⟩ := not_subset.mp hne
  obtain ⟨i,hi,hd⟩ := exists_of_ssubset ht
  have ha := (mem_filter.mp he).2
  have hb : B e ∈ S := by
    by_contra hy
    exact ho' (mem_filter.mpr ⟨mem_univ _,by specialize hf e; grind⟩)
  obtain ⟨hi',h₁,h₃⟩ := mem_filter.mp hi
  have hna : A i ≠ u := fun he =>
    hd (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,he⟩,h₃⟩)
  have hbi := ((mem_filter.mp hi').2).resolve_left hna
  have hbe : B e ≠ u := ha ▸ (hloop e).symm
  have hf' : Flip A B a b S := by intro e; specialize hf e; grind
  apply hf'.safe
  exact ⟨e,i,B e,A i,decide_eq_true he,decide_eq_false (fun hh => hna (mem_filter.mp hh).2),
    .inl ⟨ha,rfl⟩,.inr ⟨hbi,rfl⟩,hf.bypass hn u hu _ hb _ h₁ hbe hna⟩

theorem stage_filter (hf : Flip a b A B S) (hu : u ∈ S) :
    let T := (exits A u).filter fun e => B e ∈ S
    T ⊆ Missing.inner A B S u ∧ (exits A u).card ≤ T.card + (Missing.ports a b S u).card := by
  intro T
  constructor
  · intro e he
    obtain ⟨he,he'⟩ := mem_filter.mp he
    have ha := (mem_filter.mp he).2
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,.inl ha⟩,ha.symm ▸ hu,he'⟩
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro e he
  by_cases hi : B e ∈ S
  · exact mem_union_left _ (mem_filter.mpr ⟨he,hi⟩)
  have ha := (mem_filter.mp he).2
  specialize hf e
  exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,by grind⟩)

theorem stage_inward (hf : Flip a b A B S)
    (hl : ∀ e, a e ≠ b e) (hn : Separation.Nonseparable (induced a b S))
    (hu : u ∈ S) (ho : Missing.ports a b S u = ∅)
    (hd : (Missing.inner a b S u).card ≤ 3)
    (hp : Mandate.Best a b u (exits A u) (P u))
    (hs : (∃ i, B i = u ∧ A i ∈ S) ∨
      ((Missing.inner a b S u).card = 2 ∧ Safe a b u (fun e => decide (e ∈ Missing.inner a b S u)))) :
    Mandate.units (exits A u) (P u) ≤ 2 := by
  obtain ⟨ht,hh⟩ := stage_filter hf hu
  rw [ho,card_empty,add_zero] at hh
  rcases hs with ⟨i,hi,ha⟩|⟨h₂,hs⟩
  · have hne : A i ≠ u := by have := hl i; specialize hf i; grind
    have hlt : ((exits A u).filter fun e => B e ∈ S) ⊂ Missing.inner A B S u := by
      refine ⟨ht,?_⟩
      intro h'
      have hm : i ∈ Missing.inner A B S u :=
        mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,.inr hi⟩,ha,hi.symm ▸ hu⟩
      exact hne (mem_filter.mp (mem_filter.mp (h' hm)).1).2
    have hn' := card_lt_card hlt
    rw [hf.inner_eq] at hn'
    exact stage_proper hf hl hn hu (by omega) hlt (by simp [ho]) hp
  rw [hf.inner_eq] at ht
  have he := eq_of_subset_of_card_le (filter_subset _ _) hh
  rw [he] at ht
  exact stage_two hp ((card_le_card ht).trans h₂.le) (by
    intro hc
    rw [eq_of_subset_of_card_le ht (by omega)]
    exact hs)

end

end Poly.Layout.Physical.Remote
