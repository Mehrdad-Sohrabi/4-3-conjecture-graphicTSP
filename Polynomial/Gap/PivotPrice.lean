import Gap.PivotLaw

/-! # Zero surcharge on every ordinary circle with a bypass -/
noncomputable section
namespace Gap.Ear.Wiring
open Finset Links Labelled Accounts Contraction Missing Circle.Stem Assembly
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {C : Cover G} {X : Wiring C.packing G} {k : C.Piece}
  {R : Finset V} {c : ℝ}

def Rate (X : Wiring C.packing G) (k : C.Piece) (R : Finset V) (c : ℝ) :=
  GateCan G X.a X.b (fiber k) R X.level c ∨
    Nonempty (X.Pivot k) ∧ X.Down k ∧ 4 ≤ (fiber k).card ∧ R = ∅ ∧ base k ≤ c

lemma Rate.mono {d : ℝ} (h : X.Rate k R c) (hl : c ≤ d) : X.Rate k R d := by
  rcases h with h|⟨l,hd,hs,he,h⟩
  · exact .inl (h.mono hl)
  exact .inr ⟨l,hd,hs,he,h.trans hl⟩

theorem ordinary_rate (X : Wiring C.packing G) (ho : C.Ordinary k)
    (hd : X.Down k) (h₂ : (X.outs k).card = 2) (hu : X.Through k) :
    X.Rate k ∅ (base k) := by
  rcases X.together_or_separate k h₂.le with hs|⟨v,hv,hh⟩
  · obtain ⟨e,d,hne,heq⟩ := card_eq_two.mp h₂
    have hn : X.a e ≠ X.a d := fun h => hne (hs (by rw [heq];simp) (by rw [heq];simp) h)
    by_cases ha : ∃ v ∈ fiber k, v ≠ X.a e ∧ v ≠ X.a d ∧ X.Active k v
    · obtain ⟨v,hv,h₁,h₂,ha⟩ := ha
      exact .inl (X.ordered_center ho hd heq hn hv h₁ h₂ ha)
    push Not at ha
    exact .inr ⟨⟨⟨e,d,heq,hn,hu,X.one ho,ha⟩⟩,hd,C.ordinary_size ho,rfl,le_rfl⟩
  exact .inl (X.together_cycle (Cover.Installed.closed_circle X ho) hd hh hu hv)

lemma Rate.prepare (h : X.Rate k R c) :
    ∃ (l : Option (X.Pivot k)) (P : V → Finset X.Wire), (l = none → Bundle P X.a X.b) ∧
      ∀ {I : Type} [Fintype I] (p : I → ℝ) (B : I → X.Wire → Bool),
        SiteLaw X.a X.b (fiber k) p B → (l = none → Equipped P (fiber k) p B) →
        (l ≠ none → ∀ i, ∃ e ∈ X.outs k, B i e = true) →
        ∃ m : I → Piece V, (∀ i, Local G X.a X.b (fiber k) R X.level (B i) (m i)) ∧
          ∑ i, p i * (3 * length (m i)) ≤ c := by
  rcases h with ⟨P,hP,hh⟩|⟨⟨L⟩,hd,hs,rfl,hl⟩
  · exact ⟨none,P,fun _ => hP,fun p B hw he _ => hh p B hw (he rfl)⟩
  refine ⟨some L,fun _ => ∅,by simp,?_⟩
  intro I inst p B hw _ hh
  have hc : (X.J k).card = (fiber k).card := internal_count (fun e => (X.physical e).ne) L.two
  obtain ⟨U,hU,hprice⟩ := cycle_bits (J:=X.J k) (by rw [hc];exact hs)
    p B hw.pos hw.prob (fun e he => hw.marginal e (mem_filter.mp he).2.1)
  let r : X.Wire → Bool := fun _ => false
  have hp (i : I) (_ : Disjoint (fiber k) ∅) : ∃ e ∈ X.outs k, 0 < copies r (B i) e := by
    obtain ⟨e,he,he'⟩ := hh (by simp) i
    exact ⟨e,he,by simp [copies,he']⟩
  refine ⟨_,fun i => toggle_local hd (hU i) L.two (hp i),?_⟩
  rw [cycle_price hw U r]
  have he : (∑ e ∈ X.outs k, price r e) = 4 := by norm_num [price,r,L.size]
  rw [hc] at hprice
  rw [he]
  unfold base at hl
  linarith

end Gap.Ear.Wiring
