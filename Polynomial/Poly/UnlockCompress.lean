import Poly.UnlockWeak
import Poly.UnlockAutomatic
import Gap.ReplacementCut

/-! # A computed virtual edge with its own label
Transfer the contract-and-suppress argument of Gap.ReplacementCut
to the virtual label followed by the physical edge list. -/
namespace Poly.Unlock.Seam
open GraphicTSP Finset Sum Gap Gap.Slots Gap.Labelled Gap.Links Gap.Separation Gap.Replacement
open Gap.Replacement.Contract
open scoped Classical
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {a b s t : V} {u v : W} {K : SimpleGraph (V ⊕ W)} {d : Label K (squash a)}

omit [DecidableEq V] [Fintype W] [DecidableEq W] in
theorem physical_label (h : Replacement.Cut K a b u v)
    (hd : (old K (squash a)).joins d (inl b) (inr v))
    (e : Label K (squash a)) (hne : e ≠ d) :
    (old K (squash a)).a e = inl ((contracted K (squash a)).a e) ∧
    (old K (squash a)).b e = inl ((contracted K (squash a)).b e) := by
  let L := old K (squash a)
  have hloop : squash a (L.a e) ≠ squash a (L.b e) := loopless e
  have he : K.Adj (L.a e) (L.b e) := e.property.1
  change L.a e = inl (squash a (L.a e)) ∧ L.b e = inl (squash a (L.b e))
  have hx : ¬ L.joins e (inl b) (inr v) := fun hj => hne (Contract.unique hj hd)
  unfold Ends.joins at hx
  cases h₁ : L.a e with
  | inl i =>
    cases h₂ : L.b e with
    | inl j => exact ⟨rfl,rfl⟩
    | inr j =>
      rw [h₁,h₂] at he hloop
      simp only [squash] at hloop
      have := h.only i j he
      grind
  | inr j =>
    cases h₂ : L.b e with
    | inl i =>
      rw [h₁,h₂] at he hloop
      simp only [squash] at hloop
      have := h.only i j he.symm
      grind
    | inr i =>
      rw [h₁,h₂] at hloop
      exact (hloop rfl).elim

omit [DecidableEq W] in
theorem small (h : Replacement.Cut K a b u v)
    (hd : (old K (squash a)).joins d (inl b) (inr v)) (i : V) :
    let L := contracted K (squash a)
    (inc L.a L.b i).card ≤ (neigh K (inl i)).card := by
  intro L
  let X := old K (squash a)
  let other (e : Label K (squash a)) := if L.a e = i then L.b e else L.a e
  let f (e : Label K (squash a)) : V ⊕ W :=
    if e = d then inr (if i = a then u else v) else inl (other e)
  have pair (e : Label K (squash a)) (he : e ∈ inc L.a L.b i) :
      L.joins e i (other e) := by
    have := (mem_filter.mp he).2
    unfold Ends.joins other
    split <;> grind
  have oldpair (e : Label K (squash a)) (he : e ∈ inc L.a L.b i) (hne : e ≠ d) :
      X.joins e (inl i) (f e) := by
    have hp := pair e he
    have ha : X.a e = inl (L.a e) ∧ X.b e = inl (L.b e) := physical_label h hd e hne
    unfold f
    rw [ite_eq_right hne]
    unfold Ends.joins at hp ⊢
    grind
  apply card_le_card_of_injOn f
  · intro e he
    apply mem_neigh.mpr
    by_cases hn : e = d
    · subst e
      have hp := pair d he
      have hx : L.joins d b a := projects hd
      unfold Ends.joins at hp hx
      have hi : i = a ∨ i = b := by grind
      simp only [f,ite_true]
      split
      · rename_i he; exact he.symm ▸ h.left
      · rename_i he; rw [hi.resolve_left he]; exact h.right
    have ht : K.Adj (X.a e) (X.b e) := e.property.1
    rcases oldpair e he hn with hp|hp
    · rwa [hp.1,hp.2] at ht
    · rw [hp.1,hp.2] at ht
      exact ht.symm
  · intro e he j hj heq
    by_cases h₁ : e = d
    · by_cases h₂ : j = d
      · exact h₁.trans h₂.symm
      simp [f,h₁,h₂] at heq
    by_cases h₂ : j = d
    · simp [f,h₁,h₂] at heq
    have hp := oldpair e he h₁
    rw [heq] at hp
    exact Contract.unique hp (oldpair j hj h₂)


section Morphism
variable {E D : Type} [Fintype E] [Fintype D] {L : Ends V E} {H : Ends V D}

theorem transfer (f : E → D) (hf : Function.Bijective f)
    (hh : ∀ e, H.joins (f e) (L.a e) (L.b e)) (h : Order.Basis H s t) :
    Order.Basis L s t := by
  have hl (e) : L.a e ≠ L.b e := by
    have := h.loopless (f e)
    have he := hh e
    unfold Ends.joins at he
    grind
  have hd (i) : (inc L.a L.b i).card ≤ (inc H.a H.b i).card := by
    apply card_le_card_of_injOn f _ hf.1.injOn
    intro e he
    have hn := hh e
    unfold Ends.joins at hn
    simp only [inc] at he ⊢
    grind
  refine ⟨h.different,hl,h.conn.mono ?_,?_,fun i => (hd _).trans (h.high _),(hd s).trans h.source⟩
  · intro i j hij
    obtain ⟨hne,g,hg⟩ := hij
    obtain ⟨e,rfl⟩ := hf.2 g
    refine ⟨hne,e,?_⟩
    have he := hh e
    unfold Ends.joins at *
    grind
  intro S e hi hj
  have pass {g : D} (hg : g ≠ f e) (he : H.a g ∈ S ↔ H.b g ∉ S) :
      ∃ z, z ≠ e ∧ (L.a z ∈ S ↔ L.b z ∉ S) := by
    obtain ⟨z,rfl⟩ := hf.2 g
    have ht := hh z
    unfold Ends.joins at ht
    exact ⟨z,fun he => hg (congrArg _ he),by grind⟩
  rcases hh e with he|he
  · obtain ⟨z,hz,hx⟩ := h.bridge S (f e) (by rwa [he.1]) (by rwa [he.2])
    exact pass hz hx
  obtain ⟨z,hz,hx⟩ := h.bridge Sᶜ (f e) (by simpa [he.1]) (by simpa [he.2])
  simp only [mem_compl] at hx
  exact pass hz (by tauto)

end Morphism
end Poly.Unlock.Seam
