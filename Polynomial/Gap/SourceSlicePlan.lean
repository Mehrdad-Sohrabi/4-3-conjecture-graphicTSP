import Gap.SourceSlice

/-! Label the order with a unique successor at the second exit. -/
noncomputable section
namespace Gap.Source.Slice

open Finset Slots Lines Shore Labelled
open scoped Classical
variable {X V D : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    [Fintype D] {G : SimpleGraph V} {s t r : V} {U : Finset V}
    {L : Exterior X V D} {d e : D}

theorem edge_order (hg : TwoConnected G) (hn : 3 ≤ Fintype.card V)
    {f : V → ℕ} (hf : Function.Injective f)
    (hdown : ∀ i, i ≠ t → ∃ j, G.Adj i j ∧ f j < f i) :
    ∃ (E : Type) (_ : Fintype E) (a b : E → V),
      (∀ e, G.Adj (a e) (b e)) ∧ noBridge a b ∧ (∀ e, f (b e) < f (a e)) ∧
      (∀ v, (inc a b v).card ≤ (neigh G v).card) ∧
      (∀ v, v ≠ t → ∃ e, a e = v) ∧
      (∀ i j, G.Adj i j → f i < f j → ∃ e, b e = i ∧ a e = j) ∧
      (∀ d e, a d = a e → b d = b e → d = e) ∧
      (∀ r, r ≠ t → ∀ U : Finset V, (neigh G r \ U).card = 1 →
        (∀ i ∈ U, f r < f i) → (exits a r).card = 1) := by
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
  refine ⟨E,inferInstance,a,b,adj,?_,lt,hle,?_,?_,inj,?_⟩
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
  · intro i j hij hlt
    exact ⟨⟨(j,i),hij.symm,hlt⟩,rfl,rfl⟩
  intro r hrt U hr habove
  apply le_antisymm
  · rw [← hr]
    apply card_le_card_of_injOn b
    · intro e he
      have ha : a e = r := (mem_filter.mp he).2
      have hh := adj e
      have hl := lt e
      rw [ha] at hh hl
      exact mem_sdiff.mpr ⟨mem_neigh.mpr hh,fun hi => (habove _ hi).not_ge hl.le⟩
    intro e he d hd eq
    exact inj e d ((mem_filter.mp he).2.trans (mem_filter.mp hd).2.symm) eq
  obtain ⟨j,hj,hl⟩ := hdown r hrt
  exact card_pos.mpr ⟨⟨(r,j),hj,hl⟩,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩

theorem label_order (hg : TwoConnected G) (hn : 3 ≤ Fintype.card V)
    {f : V → ℕ} (hf : Function.Injective f)
    (hdown : ∀ i, i ≠ t → ∃ j, G.Adj i j ∧ f j < f i) :
    ∃ (E : Type) (_ : Fintype E) (a b : E → V),
      (∀ e, G.Adj (a e) (b e)) ∧ noBridge a b ∧ (∀ e, f (b e) < f (a e)) ∧
      (∀ v, (inc a b v).card ≤ (neigh G v).card) ∧
      (∀ v, v ≠ t → ∃ e, a e = v) ∧
      (∀ i j, G.Adj i j → f i < f j → ∃ e, b e = i) ∧
      (∀ r, r ≠ t → ∀ U : Finset V, (neigh G r \ U).card = 1 →
        (∀ i ∈ U, f r < f i) → (exits a r).card = 1) := by
  obtain ⟨E,inst,a,b,adj,hb,lt,hle,hd,hu,_,hx⟩ := edge_order hg hn hf hdown
  refine ⟨E,inst,a,b,adj,hb,lt,hle,hd,?_,hx⟩
  intro i j he hl
  obtain ⟨e,h₁,_⟩ := hu _ _ he hl
  exact ⟨e,h₁⟩

theorem orient (h : Slice G t r U) (hg : TwoConnected G)
    (hsub : Subcubic G) (htr : t ≠ r) (hc : s ∈ U) (hs : (neigh G s).card = 2)
    (hr : (neigh G r \ U).card = 1) :
    ∃ (E : Type) (_ : Fintype E) (a b : E → V) (f : V → ℕ),
      Plan G s t a b f ∧ (exits a r).card = 1 := by
  have hst := (h.inside _ hc).1
  have hn : 3 ≤ Fintype.card V := by
    have h := card_lt_univ_of_notMem (s := neigh G s) (x := s) (by simp)
    omega
  obtain ⟨f,hf,hdown,hup,habove⟩ := h.order hg hc hs hr
  obtain ⟨E,inst,a,b,adj,hb,lt,hle,hd,hu,hx⟩ := label_order hg hn hf hdown
  refine ⟨E,inst,a,b,f,⟨hst,adj,hb,lt,(hle s).trans hs.le,
    fun v => (hle v).trans (hsub v),hd,?_⟩,hx r htr.symm U hr habove⟩
  intro i hi hit
  obtain ⟨j,hij,hlt⟩ := hup i hi hit
  exact hu i j hij hlt

theorem network (h : Slice G t r U) (hg : TwoConnected G)
    (hsub : Subcubic G) (htr : t ≠ r) (hc : s ∈ U) (hs : (neigh G s).card = 2)
    (hr : (neigh G r \ U).card = 1) (he : L.Effective s)
    (ha : Exit L r d) (_hp : Exit L t e) : TwoLaw G L t r d e := by
  obtain ⟨E,inst,A,B,f,hplan,honly⟩ := h.orient hg hsub htr hc hs hr
  have h' : Second L A B t s r d := ⟨ha,htr.symm,(h.inside _ hc).2.symm,.inr honly⟩
  exact h'.network hplan he e

end Gap.Source.Slice
