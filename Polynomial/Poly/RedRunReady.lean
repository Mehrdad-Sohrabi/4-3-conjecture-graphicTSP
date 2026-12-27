import Poly.RedRunMix

/-! # An exit pair and a separate interior signal on protected triples -/
namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Gap.Missing Gap.Accounts Poly.Outer.Direct Poly.Layout Poly.Repair Dispatch Trim
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r : C.Piece}
    {k : C.Piece} {P : Fin n → Finset X.Wire}


theorem redTriple_reassigned (h : Recorded d C) (hw : Written d C X w)
    (ho : Downward X)
    (hq : Outer.Requests (encoding h hw) (recipe (job d C r) w).1.2 P)
    (hb : Bundle P X.a X.b) :
    ∃ Q, Outer.Requests (encoding h hw) (redTripleScript (job d C r) w).1.2 Q ∧ Bundle Q X.a X.b ∧
      (∀ k, (Leaves d C w r k ∨ name d C k ∈ arms (job d C r) w) →
        C.circlePart k → ∀ v ∈ fiber k, Q v = X.requestAt k v) ∧
      (∀ k, ¬(Leaves d C w r k ∨ name d C k ∈ arms (job d C r) w) → ∀ v ∈ fiber k, Q v = P v) ∧
      (∀ k, Leaves d C w r k → ¬C.circlePart k → RingReady X k Q) := by
  obtain ⟨R,hr,hb',hi,hd⟩ := red_reassigned h hw hq hb
  obtain ⟨T,ht,hb'',hs⟩ := gates_spec h hw
  obtain ⟨hu,hj⟩ := innerGates_spec h hw
  let U := redTripleNames (job d C r) w
  have hx (k) : name d C k ∈ U ↔ Leaves d C w r k ∧ ¬ C.circlePart k ∧ ThreeCalls X k :=
    redTripleNames_iff h hw (ho k)
  refine ⟨_,divide h hw (red_merge_req h hw ht hu) hr U,?_,?_,?_,?_⟩
  · intro v
    rw [splitReq]
    split
    · rw [redReq]
      split
      · exact hj v
      exact hb'' v
    exact hb' v
  · intro k hk hc v hv
    have hn : name d C k ∉ U := fun hh => ((hx k).mp hh).2.1 hc
    rw [split_at h hv,ite_eq_right hn]
    exact ((hi k hk).resolve_right (fun hh => hh.2.1 hc)).2 v hv
  · intro k hk v hv
    have hn : name d C k ∉ U := fun hh => hk (.inl ((hx k).mp hh).1)
    rw [split_at h hv,ite_eq_right hn,hd k hk v hv]
  intro k hk hc
  by_cases he : name d C k ∈ U
  · refine .inr (.inl ⟨((hx k).mp he).2.2,T,fun v _ => hs v,?_⟩)
    intro v hv
    rw [split_at h hv,ite_eq_left he,redReq,redReq,internals_eq X hv]
  rcases hi k (.inl hk) with ⟨hn,hi⟩|⟨_,_,hz,hg⟩
  · refine .inr (.inr ⟨hn.resolve_left hc,fun hh => he ((hx k).mpr ⟨hk,hc,hh⟩),?_⟩)
    intro v hv
    rw [split_at h hv,ite_eq_right he,hi v hv]
  refine .inl ⟨hz,?_⟩
  intro v hv
  rw [split_at h hv,ite_eq_right he]
  exact hg v hv

end Poly.Layout.Physical
