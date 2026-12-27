import Poly.MarkElection

/-! # Selection from the actual tree and the centres computed on its complement -/
namespace Poly.Layout.Mark
open Trim Gap Gap.Links GraphicTSP GraphicTSP.PolyTime Ballot
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical

variable {V : Type} {I : V → ℕ} {vs : List ℕ} {A : Rows} {G : SimpleGraph V}
    {w : Wood} {T : Links.Tree V} {D : V → Prop} {K : Type} {site : V → V → K}
    {a : Rows} {d : T.KeptV D}

variable (h : Carved I vs A G w T D) (H : (T.pieces D G site).Centers h.trunk.regrade)

abbrev Coupon (d : T.KeptV D) :=
  Choice (tests h.trunk.regrade H.network.site d H.ends) H.ends

def CentersOK :=
  ∀ x : T.Remote D, centerAt A vs w (I x.val) =
    (I (H.hub (T.group D G x)).val,I (H.anchor (T.group D G x)))

def Elected (C : Coupon h H d) (l : List (Pair × Bool)) :=
  Exact (fun e => (h.link H e).1) C l

theorem result [Fintype V] [Nontrivial (T.KeptV D)]
    (hg : TwoConnected G) (hn : 3 ≤ Fintype.card V) (d : T.KeptV D)
    (ha : Siblings (fun i => I i.val) (T.pruned D)
      (fun i => site (T.parent i.val) i.val) a) :
    ∃ H : (T.pieces D G site).Centers h.trunk.regrade, CentersOK h H ∧
      ∃ C : Coupon h H d, Elected h H C (directed w a (I d.val) (links A vs w)) := by
  obtain ⟨H,hc⟩ := h.build hg site
  refine ⟨H,hc,?_⟩
  exact orient (L:=H.ends) (J:=h.link H) (s:=H.network.site) h.trunk.regraded ha d
    (h.link_inj H) (fun _ => h.link_mem H hc) (fun _ => rfl)
    (fun r => H.network.guarded hg hn r.property)

theorem dummy (C : Coupon h H d)
    (hp : T.parent d.val = T.root) (hc : (T.pruned D).hasChild d)
    (e : ↥C.chosen) : C.tail e ≠ d :=
  Links.Tree.no_dummy (B:=h.trunk.regrade) (site:=H.network.site) (atEnd:=h.trunk.regrade.mark H.network.site H.ends)
    (base:=base) (kind:=kind) C d (Subtype.ext hp) hc (fun r => r.property) e

end Poly.Layout.Mark
