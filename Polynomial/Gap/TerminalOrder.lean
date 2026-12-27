import Gap.Round
import Gap.Slots

/-! # A bipolar orientation with prescribed terminals

Temporarily make the two endpoints adjacent in the simple graph to obtain
the order. Label the actual edges separately. The extra parity edge of
Section 8 will be a new label, even if the terminals were already adjacent.
-/
namespace Gap.Terminal
open Finset Slots Labelled
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {s t : V}

private def augmented (G : SimpleGraph V) (s t : V) (hst : s ≠ t) : SimpleGraph V where
  Adj i j := G.Adj i j ∨ (i = s ∧ j = t) ∨ (i = t ∧ j = s)
  symm := ⟨fun _ _ h => h.elim (fun ha => .inl ha.symm) (by tauto)⟩
  loopless := ⟨fun _ h => h.elim (fun ha => ha.ne rfl) (by grind)⟩

theorem st (hg : TwoConnected G) (hst : s ≠ t) (hs : (neigh G s).Nonempty) :
    ∃ f : V → ℕ, Function.Injective f ∧
      (∀ i, i ≠ t → ∃ j, G.Adj i j ∧ f j < f i) ∧
      (∀ i, i ≠ s → i ≠ t → ∃ j, G.Adj i j ∧ f i < f j) := by
  have h : TwoConnected (augmented G s t hst) := by
    intro v S hv hn ho
    obtain ⟨u, hu, w, hw, hwv, ha⟩ := hg v S hv hn ho
    exact ⟨u, hu, w, hw, hwv, Or.inl ha⟩
  obtain ⟨f,hf,hd,hu⟩ := exists_st_of_adj h
    (show (augmented G s t hst).Adj s t from Or.inr (Or.inl ⟨rfl,rfl⟩))
  have hmax (i) (hi : i ≠ s) : f i < f s := by
    obtain ⟨j,_,hj⟩ := exists_max_image univ f ⟨s,mem_univ _⟩
    have he : j = s := by
      by_contra hjs
      obtain ⟨k, _, hk⟩ := hu j hjs
      exact hk.not_ge (hj k (mem_univ _))
    subst j
    exact lt_of_le_of_ne (hj _ (mem_univ _)) (hf.ne hi)
  refine ⟨f,hf,?_,?_⟩
  · intro i hit
    by_cases hi : i = s
    · subst i
      obtain ⟨j, hj⟩ := hs
      have ha := mem_neigh.mp hj
      exact ⟨j, ha, hmax _ ha.ne.symm⟩
    obtain ⟨j, h', hl⟩ := hd i hit
    exact ⟨j, h'.resolve_right (by tauto), hl⟩
  · intro i hi hit
    obtain ⟨j, h', hl⟩ := hu i hi
    exact ⟨j, h'.resolve_right (by tauto), hl⟩

/-- The sink has no degree restriction. An incoming edge is required
only at vertices other than the two terminals. -/
theorem orient (hg : TwoConnected G) (hst : s ≠ t) (hs : (neigh G s).card = 2)
    (hsub : ∀ v, v ≠ t → (neigh G v).card ≤ 3) :
    ∃ (E : Type) (_ : Fintype E) (a b : E → V) (f : V → ℕ),
      noBridge a b ∧ (∀ e, G.Adj (a e) (b e)) ∧ (∀ e, f (b e) < f (a e)) ∧
      (∀ v, (inc a b v).card ≤ (neigh G v).card) ∧
      (∀ v, v ≠ t → (inc a b v).card ≤ 3) ∧
      (∀ v, v ≠ t → ∃ e, a e = v) ∧ (∀ v, v ≠ s → v ≠ t → ∃ e, b e = v) := by
  have hn : 3 ≤ Fintype.card V := by
    have h := card_lt_univ_of_notMem (s := neigh G s) (x := s) (by simp)
    omega
  obtain ⟨f,hf,hdown,hup⟩ := st hg hst (card_pos.mp (by omega))
  let E := {e : V × V // G.Adj e.1 e.2 ∧ f e.2 < f e.1}
  let a := fun e : E => e.val.1
  let b := fun e : E => e.val.2
  have adj (e : E) : G.Adj (a e) (b e) := e.property.1
  have lt (e : E) : f (b e) < f (a e) := e.property.2
  have inj (e d : E) (ha : a e = a d) (hb : b e = b d) : e = d :=
    Subtype.ext (Prod.ext ha hb)
  have hle (v : V) : (inc a b v).card ≤ (neigh G v).card := by
    let other := fun e : E => if a e = v then b e else a e
    have side (e : E) (he : e ∈ inc a b v) :
        (a e = v ∧ b e = other e) ∨ (b e = v ∧ a e = other e) := by
      by_cases h' : a e = v
      · exact Or.inl ⟨h',by simp [other,h']⟩
      · exact Or.inr ⟨(mem_filter.mp he).2.resolve_left h',by simp [other,h']⟩
    apply card_le_card_of_injOn other
    · intro e he
      apply mem_neigh.mpr
      rcases side e he with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
      · rw [← h₁, ← h₂]; exact adj e
      · rw [← h₁, ← h₂]; exact (adj e).symm
    · intro e he d hd' heq
      have h₁ := lt e
      have h₂ := lt d
      rcases side e he with ⟨ha,hb⟩|⟨hb,ha⟩ <;>
        rcases side d hd' with ⟨ha',hb'⟩|⟨hb',ha'⟩ <;>
        exact inj e d (by grind) (by grind)
  refine ⟨E,inferInstance,a,b,f,?_,adj,lt,hle,fun v hv => (hle v).trans (hsub v hv),?_,?_⟩
  · intro S e ha hb
    obtain ⟨u,hu,v,hv,huv,hne⟩ := hg.bridgeless hn S _ _ ha hb (adj e)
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
  · intro i hi
    obtain ⟨j,hij,hlt⟩ := hdown i hi
    exact ⟨⟨(i,j),hij,hlt⟩,rfl⟩
  · intro i hi hit
    obtain ⟨j,hij,hlt⟩ := hup i hi hit
    exact ⟨⟨(j,i),hij.symm,hlt⟩,rfl⟩

end Gap.Terminal
