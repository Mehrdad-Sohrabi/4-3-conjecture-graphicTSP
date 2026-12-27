import Poly.SortedInternal

/-! # Transferring direct prices to the alternative table -/
namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Gap.Missing Gap.Accounts Poly.Outer.Direct Poly.Layout Poly.Repair Dispatch Trim
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r : C.Piece}
    {k : C.Piece} {P : Fin n → Finset X.Wire}

theorem switch_local {U : List ℕ} {R : Finset (Fin n)} {c : ℝ} {Q : Fin n → Finset X.Wire}
    (hp : Mode d U X k R c P) (he : ∀ i ∈ fiber k, Q i = P i) :
    Mode d U X k R c Q := by
  unfold Mode at hp ⊢
  split
  · rename_i hh
    rw [ite_eq_left hh] at hp
    obtain ⟨a,b,h,f,hf,hs⟩ := hp
    refine ⟨a,b,h,f,?_,hs⟩
    intro hd
    rcases hf hd with h|⟨v,hv,hm⟩|h
    · exact .inl h
    · exact .inr (.inl ⟨v,hv,by rw [he v hv];exact hm⟩)
    exact .inr (.inr h)
  rename_i hh
  rw [ite_eq_right hh] at hp
  intro I inst p B
  exact Outer.Direct.Rule.localize hp he p B

theorem reassigned (h : Recorded d C) (hw : Written d C X w)
    (hq : Outer.Requests (encoding h hw) (recipe (job d C r) w).1.2 P)
    (hb : Bundle P X.a X.b) :
    ∃ Q, Outer.Requests (encoding h hw) (alternate (job d C r) w).1.2 Q ∧ Bundle Q X.a X.b ∧
      (∀ k, Leaves d C w r k → ∀ v ∈ fiber k, Q v = X.requestAt k v) ∧
      (∀ k, ¬Leaves d C w r k → ∀ v ∈ fiber k, Q v = P v) := by
  obtain ⟨hi,hj⟩ := innerGates_spec h hw
  refine ⟨_,divide h hw hi hq (terminals (job d C r) w),?_,?_,?_⟩
  · intro v
    rw [splitReq]
    split
    · exact hj v
    exact hb v
  · intro k hk v hv
    rw [split_at h hv,ite_eq_left (show name d C k ∈ _ from hk),internals_eq X hv]
  intro k hk v hv
  rw [split_at h hv,ite_eq_right (show name d C k ∉ _ from hk)]

end Poly.Layout.Physical
