import Poly.SortedChange

/-! # Settlement with internal requests at the terminal pieces -/
namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Gap.Missing Gap.Accounts Poly.Outer.Direct Poly.Layout Poly.Repair Dispatch Trim
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r : C.Piece}
    {k : C.Piece} {P : Fin n → Finset X.Wire}

open Poly.Weave Poly.Kernel

def InteriorPaid (C : Cover G) (d : Record) : Prop :=
  ∃ r : C.Piece,
  let j := job d C r
  let w := layout j
  let l := Outer.joint (alternate j w).1
  ∀ (h : Recorded d C) (X : Wiring C.packing G) (hw : Written d C X w), Normal X r →
    Mandate.Balanced X ({r} : Finset C.Piece)ᶜ →
    (∀ k, Leaves d C w r k → Mandate.Remaining X r k) →
    ∀ v : Fin n, C.owner v = r → ∀ Q : Fin n → Finset X.Wire, Outer.Bundled (encoding h hw) Q l →
      (∀ k, Leaves d C w r k → ∀ i ∈ fiber k, Q i = X.requestAt k i) →
      ∃ f : C.Piece → ℝ, (∀ k, Leaves d C w r k →
        Earns G (fiber k) v X.level (fun i =>
          Hybrid.shared ((graphInput G,d),v.val) w (Hybrid.state l i)) (weight l)
          (Weave.station (graphInput G,d) w (name d C k)) (f k)) ∧
        ∑ k ∈ univ.filter (Leaves d C w r), f k ≤ ∑ k ∈ univ.filter (Leaves d C w r), limit r k

theorem internal_hybrid (h : Recorded d C) (hg : TwoConnected G) (hn : 3 ≤ Fintype.card (Fin n))
    (hs : InteriorPaid C d) :
    ∃ (r : C.Piece) (v : Fin n), C.owner v = r ∧
      let j := job d C r
      let w := layout j
      Bounds C (Hybrid.run ((graphInput G,d),v.val) w (alternate j w) (terminals j w)) := by
  obtain ⟨r,hs⟩ := hs
  obtain ⟨X,hw,hr,he,ha,hl,hb,hp,hx⟩ := Mandate.outcome h hg hn r
  let j := job d C r
  let w := layout j
  have ho := down hr he
  have hm : Normal X r := ⟨hr,he,ha,hl,fun k hk => hb.1 k (by simp [hk])⟩
  obtain ⟨P,hq,ht⟩ := local_plan h hw r
  obtain ⟨v,hv,hv'⟩ := anchored hg hm h hw ht
  have heq : @Finset.univ C.Piece SetLike.instFintype = (univ : Finset C.Piece) := by ext; simp
  simp only [Finset.compl_eq_univ_sdiff,heq] at hb hs
  obtain ⟨Q,hq',hb',hi,hd⟩ := reassigned h hw hq (ht.safe ho hp)
  have hz := valid_plan h hw _ hq' hb'
  obtain ⟨f,hf,hc⟩ := hs h X hw hm hb hx v hv Q hz hi
  refine ⟨r,v,hv,Hybrid.bounds h hw ho v (alternate j w).1.2 (switches j w) (terminals j w) hz
    (fun k => if Leaves d C w r k then f k else limit r k) ?_ ?_⟩
  intro l k
  split
  · rename_i hh
    have hk : Leaves d C w r k := hh
    rw [ite_eq_left hk]
    exact hf k hk
  rename_i hh
  have hk : ¬ Leaves d C w r k := hh
  rw [ite_eq_right hk]
  obtain ⟨R,hR,hm'⟩ := (hv' k).resolve_left hk
  exact ⟨R,hR,switch_local hm' (hd k hk)⟩
  rw [heq]
  exact balanced hc

end Poly.Layout.Physical
