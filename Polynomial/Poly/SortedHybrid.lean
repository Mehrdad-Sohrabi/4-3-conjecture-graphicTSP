import Poly.SortedInvoice
import Poly.WeaveHybrid

/-! # Combining a residual price with all the verified direct prices -/
namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Gap.Missing Gap.Accounts Poly.Outer.Direct Poly.Layout Poly.Repair Dispatch Trim
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r : C.Piece}
    {k : C.Piece} {P : Fin n → Finset X.Wire}

open Poly.Weave Poly.Kernel

theorem valid_plan (h : Recorded d C) (hw : Written d C X w)
    (A : Outer.Table) (hq : Outer.Requests (encoding h hw) A P)
    (hb : Bundle P X.a X.b) :
    Outer.Bundled (encoding h hw) P (Outer.joint (graph (graphInput G,d) w.1,A)) := by
  have ha := order_independent X
  have hl (e) : first X e ≠ second X e := by
    have hn := (X.physical e).ne
    rcases ha e with ⟨hi,hj⟩|⟨hi,hj⟩ <;> rw [hi,hj]
    · exact hn
    exact hn.symm
  exact hq.bundle hl (ha.bundled hb) (ha.robust X.expanded)

theorem hybrid (h : Recorded d C) (hg : TwoConnected G) (hn : 3 ≤ Fintype.card (Fin n))
    (hs : Funded C d) :
    ∃ (r : C.Piece) (v : Fin n), C.owner v = r ∧
      let j := job d C r
      let w := layout j
      Bounds C (Hybrid.run ((graphInput G,d),v.val) w (recipe j w) (terminals j w)) := by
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
  obtain ⟨f,hf,hc⟩ := hs X hw hm hb hx v hv
  have hz := valid_plan h hw _ hq (ht.safe ho hp)
  refine ⟨r,v,hv,Hybrid.bounds h hw ho v (recipe j w).1.2 (switches j w) (terminals j w) hz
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
  exact (hv' k).resolve_left hk
  rw [heq]
  exact balanced hc

end Poly.Layout.Physical
