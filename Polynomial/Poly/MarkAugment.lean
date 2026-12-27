import Poly.MarkSafe

/-! # The visited directed pairs implement a valid augmented pruned tree -/
namespace Poly.Layout.Mark
open Trim Gap Gap.Links GraphicTSP GraphicTSP.PolyTime Ballot
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical
variable {V : Type} {I : V → ℕ} {vs : List ℕ} {A : Rows} {G : SimpleGraph V}
    {w : Wood} {T : Links.Tree V} {D : V → Prop} {K : Type} {site : V → V → K}
    {a : Rows} {d : T.KeptV D}
variable {h : Carved I vs A G w T D} {H : (T.pieces D G site).Centers h.trunk.regrade}
    {C : Coupon h H d} {l : Slate}

open Finset
noncomputable section

variable {exit : T.Group D G → T.KeptV D} {root : T.Group D G → T.PiecePoint D G site}
    {F : Woods root}


def Presents (I : V → ℕ) (T : Links.Tree V) (D : V → Prop) (G : SimpleGraph V)
    (s : T.KeptV D → K) (d : T.KeptV D) (pairs : List Pair) :=
  ∃ (U E : Type) (_ : Fintype U) (_ : Fintype E), ∃ M : T.Augmented D G U E,
    (T.pruned D).Bypass Subtype.val (M.p ∘ M.a) (M.p ∘ M.b) ∧
    (T.pruned D).Guard s d Subtype.val (M.p ∘ M.a) (M.p ∘ M.b) ∧
    (∀ e, M.p (M.a e) = d.val → M.p (M.b e) = T.root) ∧
    (∀ z, z ∈ pairs ↔ ∃ e, (I (M.p (M.a e)),I (M.p (M.b e))) = z)

variable [Fintype V]

set_option maxHeartbeats 1200000 in
theorem Elected.presents (he : Elected h H C l) (hc : CentersOK h H)
    (bound : ∀ v, I v < A.length) (ht : ∀ v, T.Kept D v → v ≠ T.root → G.Adj v (T.parent v))
    (hp : T.parent d.val = T.root) (hd : (T.pruned D).hasChild d) :
    Presents I T D G (fun v => site (T.parent v.val) v.val) d (expand (A,vs,w,l)) := by
  obtain ⟨exit,root,F,g,hr,hF,hx,hb,hg⟩ := he.safe hc
  let B := h.trunk.regrade
  let s := H.network.site
  let b := base (B:=B) (s:=s) (d:=d)
  have hs : B.complete b kind := standard
  have hbypass := Choice.Stars.bypass (B:=B) (site:=s) (atEnd:=B.mark s H.ends)
    (base:=b) (kind:=kind) (Pieces.stars C) F (pin C) exit hs (pin_group C) hx
  have hguard := Choice.Stars.guard (B:=B) (site:=s) (d:=d)
    (base:=b) (kind:=kind) (Pieces.stars C) F (pin C) exit
    (fun u c hu => ⟨⟨(u,.site c),hu⟩,rfl,rfl⟩) (pin_group C) hx
  have hinj : Function.Injective (pos C F) := T.piece_inj D G site
  have huniq := Pieces.mark_unique (B:=B) (base:=b) (kind:=kind) C F (pin C) exit (one_out C F)
  refine ⟨Place C F,Arc C F,inferInstance,inferInstance,
    ⟨pos C F,src C F,dst C F exit,g,hinj,?_,?_,huniq,physical C F hr ht,hb,hg,?_,?_⟩,
    hbypass.map _ hinj,hguard.map _ hinj,at_dummy C F exit hp hd,he.all_arcs hc hr hF bound⟩
  · exact fun v hv => ⟨.inl ⟨v,hv⟩,rfl⟩
  · intro v hv hn
    exact ⟨.inl (.inl ⟨⟨v,hv⟩,fun he => hn (congrArg Subtype.val he)⟩),rfl,rfl⟩
  · rintro (v|z) hv hn
    · exact two_out C F v (fun h => hn (congrArg Subtype.val h))
    exact ((T.pieces D G site).apart z.val.fst ⟨_,hv⟩ z.val.snd.property).elim
  rintro (v|z) hh
  · exact (hh v.property).elim
  exact one_out C F z

theorem implement (h : Carved I vs A G w T D) [Nontrivial (T.KeptV D)]
    (hg : TwoConnected G) (hn : 3 ≤ Fintype.card V) (d : T.KeptV D)
    (ha : Siblings (fun i => I i.val) (T.pruned D)
      (fun i => site (T.parent i.val) i.val) a)
    (bound : ∀ v, I v < A.length) (ht : ∀ v, T.Kept D v → v ≠ T.root → G.Adj v (T.parent v))
    (hp : T.parent d.val = T.root) (hd : (T.pruned D).hasChild d) :
    Presents I T D G (fun v => site (T.parent v.val) v.val) d
      (expand (A,vs,w,directed w a (I d.val) (links A vs w))) := by
  obtain ⟨H,hc,C,he⟩ := result h hg hn d ha
  exact he.presents hc bound ht hp hd

end
end Poly.Layout.Mark
