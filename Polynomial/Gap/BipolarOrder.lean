import Gap.Bipolar

/-! # Using the actual graph labels for a bipolar order -/
noncomputable section
namespace Gap.Bipolar
open Finset Labelled Missing Slots
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {t : V}

def out (G : SimpleGraph V) (f : V → ℕ) (v : V) :=
  ((neigh G v).filter fun u => f u < f v).card

theorem priced (hn : 4 ≤ Fintype.card V) (h : TwoConnected G)
    (f : V → ℕ) (hf : Function.Injective f)
    (hdown : ∀ i, i ≠ t → ∃ j, G.Adj i j ∧ f j < f i) :
    ∃ m, Tour G m ∧ 3 * length m ≤
      2 * ∑ v, (charge (neigh G v).card (out G f v) : ℝ) := by
  let E := {e : V × V // G.Adj e.1 e.2 ∧ f e.2 < f e.1}
  let a := fun e : E => e.val.1
  let b := fun e : E => e.val.2
  have adj (e : E) : G.Adj (a e) (b e) := e.property.1
  have lt (e : E) : f (b e) < f (a e) := e.property.2
  have inj (e d : E) (ha : a e = a d) (hb : b e = b d) : e = d :=
    Subtype.ext (Prod.ext ha hb)
  have label (u v : V) (huv : G.Adj u v) :
      ∃ e, (a e = u ∧ b e = v) ∨ (a e = v ∧ b e = u) := by
    rcases lt_or_gt_of_ne (hf.ne huv.ne) with hl|hl
    · exact ⟨⟨(v,u),huv.symm,hl⟩,.inr ⟨rfl,rfl⟩⟩
    · exact ⟨⟨(u,v),huv,hl⟩,.inl ⟨rfl,rfl⟩⟩
  have hb : noBridge a b := by
    intro S e ha hb
    obtain ⟨u,hu,v,hv,huv,hne⟩ := h.bridgeless (by omega) S _ _ ha hb (adj e)
    rcases lt_or_gt_of_ne (hf.ne huv.ne) with hl|hl
    · let d : E := ⟨(v,u),huv.symm,hl⟩
      refine ⟨d,?_,?_⟩
      · intro he
        have he' : v = a e := congrArg a he
        exact hv (he'.symm ▸ ha)
      · change v ∈ S ↔ u ∉ S
        simp [hv,hu]
    · let d : E := ⟨(u,v),huv,hl⟩
      refine ⟨d,?_,?_⟩
      · intro he
        exact hne.elim (fun hu' => hu' (congrArg a he)) (fun hv' => hv' (congrArg b he))
      · change u ∈ S ↔ v ∉ S
        simp [hu,hv]
  have hd (v : V) : (inc a b v).card = (neigh G v).card := by
    let other := fun e : E => if a e = v then b e else a e
    have side (e : E) (he : e ∈ Labelled.inc a b v) :
        (a e = v ∧ b e = other e) ∨ (b e = v ∧ a e = other e) := by
      by_cases h' : a e = v
      · exact Or.inl ⟨h',by simp [other,h']⟩
      · exact Or.inr ⟨(mem_filter.mp he).2.resolve_left h',by simp [other,h']⟩
    apply le_antisymm
    · apply card_le_card_of_injOn other
      · intro e he
        apply mem_filter.mpr
        refine ⟨mem_univ _,?_⟩
        rcases side e he with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
        · rw [← h₁, ← h₂]
          exact adj e
        · rw [← h₁, ← h₂]
          exact (adj e).symm
      · intro e he d hd' heq
        have h₁ := lt e
        have h₂ := lt d
        rcases side e he with ⟨ha,hb⟩|⟨hb,ha⟩ <;>
          rcases side d hd' with ⟨ha',hb'⟩|⟨hb',ha'⟩ <;>
          exact inj e d (by grind) (by grind)
    apply card_le_card_of_surjOn other
    intro j hj
    obtain ⟨e,he⟩ := label v j (mem_neigh.mp hj)
    exact ⟨e,mem_filter.mpr ⟨mem_univ _,by tauto⟩,by
      have := (adj e).ne
      unfold other
      grind⟩
  have byp : Bypass a b univ := by
    intro v _ i _ j _ hiv hjv S hS
    have forward (i j : V) (hi : i ≠ v) (hj : j ≠ v) (hiS : i ∈ S) : j ∈ S := by
      by_contra hjS
      obtain ⟨u,hu,w,hw,hwv,ha⟩ := h v (S.erase v) (by simp)
        ⟨i,mem_erase.mpr ⟨hi,hiS⟩⟩ ⟨j,by simp [hjS],hj⟩
      obtain ⟨e,he⟩ := label u w ha
      obtain ⟨huv,huS⟩ := mem_erase.mp hu
      exact hw (mem_erase.mpr ⟨hwv,by specialize hS e; grind⟩)
    exact ⟨forward _ _ hiv hjv,forward _ _ hjv hiv⟩
  have ho (v : V) : (exits a v).card = out G f v := by
    apply card_bij (fun e _ => b e)
    · intro e he
      have he' := (mem_filter.mp he).2
      rw [← he']
      exact mem_filter.mpr ⟨mem_neigh.mpr (adj e),lt e⟩
    · intro e he d hd' hbd
      exact inj _ _ ((mem_filter.mp he).2.trans (mem_filter.mp hd').2.symm) hbd
    · intro j hj
      obtain ⟨ha,hlt⟩ := mem_filter.mp hj
      exact ⟨⟨(v,j),mem_neigh.mp ha,hlt⟩,mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩
  have hex (i : V) (hi : i ≠ t) : ∃ e, a e = i := by
    obtain ⟨j,hij,hlt⟩ := hdown i hi
    exact ⟨⟨(i,j),hij,hlt⟩,rfl⟩
  simpa only [load,ho] using round hb adj byp hd f lt hex

end Gap.Bipolar
