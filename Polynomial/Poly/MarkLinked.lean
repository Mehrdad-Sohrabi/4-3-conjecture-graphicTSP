import Poly.MarkClass
import Gap.EarSproutTriple

/-! # A linked outlet at another site certifies the full request at this one -/
namespace Poly.Layout.Mandate
open Trim Gap Gap.Contraction Gap.Links GraphicTSP GraphicTSP.PolyTime Finset
open Gap.Ear Gap.Ear.Wiring Gap.Missing Gap.Labelled Gap.Circle.Stem Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {n : ℕ} {M : SimpleGraph (Fin n)} {C : Cover M}
  {k : C.Piece} {X : Wiring C.packing M} {G : MGraph} {v : Fin n} {q : Bool}
  {s w : List ℕ} {P : Fin n → Finset X.Wire} {c : ℝ}


noncomputable section
variable {e d f : X.Wire}

theorem linked_ports (hl : X.LinkedExits k) (he : e ∈ X.outs k) (hf : f ∈ X.outs k)
    (hne : X.a e ≠ X.a f) :
    Safe X.a X.b (X.a e) (fun d => decide (d ∈ Missing.ports X.a X.b (fiber k) (X.a e))) := by
  obtain ⟨_,hv,hw⟩ := mem_filter.mp he
  obtain ⟨_,hi,hj⟩ := mem_filter.mp hf
  have hk : ¬Contraction.Plain k := fun hh => hne (hh _ _ (mem_fiber.mp hv) (mem_fiber.mp hi))
  have hv' := mem_fiber.mp hv
  have hw' := mt mem_fiber.mpr hw
  have hj' := mt mem_fiber.mpr hj
  have ht := X.apart hv' hw' hj' (hl _ he _ hf)
  have hh := X.member k C.subcubic (three k hk)
  have hm := Contraction.degree (M:=C.packing) (i:=X.a e) (by rwa [hv'])
  rw [← X.inner_card k _ hv] at hm
  obtain ⟨g,hg⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) hm)
  obtain ⟨hig,h₁,h₂⟩ := mem_filter.mp hg
  have hu : ∃ u ∈ fiber k, u ≠ X.a e ∧ Touch X.a X.b (X.a e) g u := by
    rcases (mem_filter.mp hig).2 with ha|hb
    · exact ⟨_,h₂,ha ▸ (X.physical g).ne.symm,.inl ⟨ha,rfl⟩⟩
    exact ⟨_,h₁,hb ▸ (X.physical g).ne,.inr ⟨hb,rfl⟩⟩
  obtain ⟨u,hu,hne',hg'⟩ := hu
  have hg₀ : g ∉ Missing.ports X.a X.b (fiber k) (X.a e) := fun hm => (mem_filter.mp hm).2.2 h₂
  have hr : Flip X.a X.b X.a X.b (fiber k) := fun _ => .inl ⟨rfl,rfl⟩
  have hb := hr.bypass hh (X.a e) hv _ hi _ hu hne.symm hne'
  refine ⟨e,g,X.b e,u,decide_eq_true (mem_filter.mpr ⟨mem_univ _,rfl,hw⟩),decide_eq_false hg₀,
    .inl ⟨rfl,rfl⟩,hg',?_⟩
  intro S hS
  have hz : X.b f ≠ X.a e := fun h => hj (h.symm ▸ hv)
  exact (ht S hS).trans ((hS f hne.symm hz).symm.trans (hb S hS))

theorem forest_free (h : X.ForestActive) (hn : ¬C.fixedSites k ⊆ (X.outs k).image X.a) :
    X.Free k := by
  obtain ⟨u,hu,hn⟩ := not_subset.mp hn
  obtain ⟨hv,_,hd,_⟩ := mem_filter.mp hu
  exact ⟨u,hv,hn,by rw [insideAt,X.inner_card k _ hv,hd],(h k _ hu).resolve_left hn⟩

theorem count_free (h : X.ForestActive)
    (hn : ((X.outs k).image X.a).card < (C.fixedSites k).card) :
    X.Free k := forest_free h fun hh => hn.not_ge (card_le_card hh)

end
end Poly.Layout.Mandate
