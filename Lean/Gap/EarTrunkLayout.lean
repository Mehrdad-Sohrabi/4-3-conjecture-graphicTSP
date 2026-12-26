import Gap.EarTrunkHigh

/-! # Simultaneous forest activation and restriction of the same-site exception -/
noncomputable section
namespace Gap.Cover
open Finset Ear Ear.Wiring Links Labelled Contraction
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (C : Cover G)
variable (hg : TwoConnected G) (hn : 3 ≤ Fintype.card V) (r : C.Piece)

include hg hn in
theorem trunk_layout :
    ∃ X : Wiring C.packing G, X.outs r = ∅ ∧ X.ForestActive ∧ (∀ k, X.LinkedExits k) ∧
      ∃ S ⊆ ({r} : Finset C.Piece)ᶜ, X.Paid S ∧ ∀ k ∉ S, k ≠ r → X.GoodAt k ∧
        (¬Contraction.Plain k → ∀ v, X.Together k v → X.Through k ∨ Obstructed C r k v) := by
  obtain ⟨X,h₀,⟨S,hs,hp,hg⟩,hl,hd,hr⟩ := C.trunk_labels hg hn r
  refine ⟨X,h₀,X.logged_active hr,hl,S,hs,hp,?_⟩
  intro k hk hn
  have h := hg k (by simp [hn]) hk
  exact ⟨h.good,fun hp v ht => or_iff_not_imp_left.mpr (h.obstruction (hd k hn) (hr k) hp ht)⟩

end Gap.Cover
