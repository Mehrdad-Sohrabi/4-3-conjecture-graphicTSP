import Poly.RedRunReady

namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Poly.Repair Dispatch Trim Poly.Weave Poly.Kernel Poly.Weave.Hybrid
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
  {X : Wiring C.packing G} {w : Solution} {r k : C.Piece} {v : Fin n}
  {P : Fin n → Finset X.Wire} {l : Coupling.Law (List Bool)}
  {a b c : ↥(fiber k)}

open Poly.Outer.Direct

variable {T : Fin n → Finset X.Wire}

theorem red_held (ht : GateAt X T k) (hc : CanHold X k)
    (hp : ∀ i ∈ fiber k, P i = redReq (X:=X) T (X.requestAt k) i) :
    Held X P k := by
  obtain ⟨v,hv,he,hh⟩ := ht.held.mpr hc
  have hn : T v ≠ ∅ := ne_empty_iff_nonempty.mpr (card_pos.mp (by omega))
  exact ⟨v,hv,by rw [hp _ hv,redReq,ite_eq_right hn,he],
    by rw [hp _ hv,redReq,ite_eq_right hn];exact hh⟩

theorem red_leave_one (ht : GateAt X T k) (hn : (X.outs k).card ≤ 3) (ha : a ≠ b) :
    T a.val = ∅ ∨ T b.val = ∅ := by
  by_contra! hh
  have ht' (i : ↥(fiber k)) (hi : (T i.val).Nonempty) : (T i.val).card = 2 ∧
      T i.val ⊆ X.outs k ∧ ∀ j ∈ T i.val, X.a j = i.val := by
    obtain ⟨h₂,he,_⟩ := (ht i.val i.property).sound hi
    refine ⟨h₂,?_,fun j hj => (mem_filter.mp (he hj)).2.1⟩
    intro e he'
    obtain ⟨_,ha,hb⟩ := mem_filter.mp (he he')
    exact mem_filter.mpr ⟨mem_univ _,ha.symm ▸ i.property,
      fun hc => hb.ne (X.level_eq k hc i.property)⟩
  obtain ⟨ha',ha'',ha₁⟩ := ht' a hh.1
  obtain ⟨hb',hb'',hb₁⟩ := ht' b hh.2
  have hd : Disjoint (T a.val) (T b.val) := disjoint_left.mpr fun i hi hj =>
    ha (Subtype.ext ((ha₁ i hi).symm.trans (hb₁ i hj)))
  have he := card_le_card (union_subset ha'' hb'')
  rw [card_union_of_disjoint hd] at he
  omega

theorem red_state (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (hz : Outer.Bundled (encoding h hw) P l) (ht : GateAt X T k)
    (hp : ∀ i ∈ fiber k, P i = redReq (X:=X) T (X.requestAt k) i)
    (hn : (X.outs k).card ≤ 3) (ha : ActivePair X k a b) :
    PairState (C:=C) k d w v l a b := by
  have ho := down hm.1 hm.2.1
  rcases red_leave_one ht hn ha.1 with hh|hh
  · exact pair_state h hw ho hz ha.1 ha.2.2.2 (inside_signal ha.2.1
      (by rw [hp _ a.property,redReq,ite_eq_left hh]))
  exact reverse_state (pair_state h hw ho hz ha.1.symm
    (fun i hi h₁ h₂ => ha.2.2.2 i hi h₂ h₁) (inside_signal ha.2.2.1
      (by rw [hp _ b.property,redReq,ite_eq_left hh])))

end Poly.Layout.Physical
