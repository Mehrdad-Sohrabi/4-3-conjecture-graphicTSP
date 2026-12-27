import Poly.MarkArcs

/-! # Every retained edge is physical, the expansion is bridgeless and the arcs descend. -/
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

theorem one_out (C : Coupon h H d) (F : Woods root) (z : F.Vertex (pin C)) :
    ∃! e, src C F e = .inr z := by
  refine ⟨.inr (.inl z),rfl,?_⟩
  rintro (x|w|e) he
  · contradiction
  · change Sum.inr (α := T.KeptV D) w = Sum.inr z at he
    rw [Sum.inr.inj he]
  contradiction

theorem physical (C : Coupon h H d) (F : Woods root) (hr : ExitRead I (A,vs,w,l) T D G site exit root)
    (ht : ∀ v, T.Kept D v → v ≠ T.root → G.Adj v (T.parent v)) (e : Arc C F) :
    G.Adj (pos C F (src C F e)) (pos C F (dst C F exit e)) := by
  rcases e with ((v|e)|(z|f))
  · exact ht _ v.val.property (fun h => v.property (Subtype.ext h))
  · exact Pieces.real_adj C e
  · change G.Adj z.val.snd.val (pos C F (F.target (pin C) exit (.inl z)))
    by_cases he : z.val = root z.val.fst
    · rw [Expansion.Forest.target,Sum.elim_inl,dite_eq_left he]
      have he' := congrArg (fun x : T.PiecePoint D G site => x.snd.val) he
      exact (Eq.mp (congrArg (G.Adj (exit z.val.fst).val) he'.symm) (hr.edge z.val.fst)).symm
    rw [Expansion.Forest.target,Sum.elim_inl,dite_eq_right he]
    exact (F.step z.val he).1.2
  exact contact C f

theorem at_dummy (C : Coupon h H d) (F : Woods root) (exit : T.Group D G → T.KeptV D)
    (hp : T.parent d.val = T.root) (hc : (T.pruned D).hasChild d)
    (e : Arc C F) (he : pos C F (src C F e) = d.val) :
    pos C F (dst C F exit e) = T.root := by
  have hn := dummy h H C hp hc
  rcases e with ((v|f)|(z|f))
  · exact (congrArg T.parent he).trans hp
  · exact (hn f.val (Subtype.ext he)).elim
  · have hi : z.val.snd.val = d.val := he
    exact ((T.pieces D G site).apart z.val.fst d
      (show d.val ∈ (T.pieces D G site).off z.val.fst from hi ▸ z.val.snd.property)).elim
  exact (hn f.val (Subtype.ext he)).elim

theorem two_out (C : Coupon h H d) (F : Woods root) (v : T.KeptV D) (hv : v ≠ h.trunk.regrade.root) :
    ∀ e f g, src C F e = .inl v → src C F f = .inl v → src C F g = .inl v →
      e ≠ f → e ≠ g → f = g := by
  let b : Arc C F := .inl (.inl ⟨v,hv⟩)
  let m : ↥C.chosen → Arc C F := fun e =>
    if h : Pieces.real C e then .inl (.inr ⟨e,h⟩) else .inr (.inr ⟨e,h⟩)
  have ht (e : Arc C F) (he : src C F e = .inl v) (hn : e ≠ b) :
      ∃ x : ↥C.chosen, C.tail x = v ∧ m x = e := by
    rcases e with ((w|f)|(z|f))
    · exact (hn (congrArg Sum.inl (congrArg Sum.inl (Subtype.ext (Sum.inl.inj he))))).elim
    · exact ⟨f.val,Sum.inl.inj he,by simp only [m,dite_eq_left f.property]⟩
    · contradiction
    exact ⟨f.val,Sum.inl.inj he,by simp only [m,dite_eq_right f.property]⟩
  have uniq (e f : Arc C F) (he : src C F e = .inl v) (hf : src C F f = .inl v)
      (hne : e ≠ b) (hnf : f ≠ b) : e = f := by
    obtain ⟨x,hx,hx'⟩ := ht e he hne
    obtain ⟨y,hy,hy'⟩ := ht f hf hnf
    have hp := h.trunk.regrade.prefixProperty H.network.site
      (h.trunk.regrade.mark H.network.site H.ends) (base (B:=h.trunk.regrade) (s:=H.network.site) (d:=d)) kind
    exact hx'.symm.trans ((congrArg m (C.unique_tail hp (hx.trans hy.symm))).trans hy')
  intro e f g he hf hg hef heg
  by_cases hb : e = b
  · exact uniq f g hf hg (hb ▸ hef.symm) (hb ▸ heg.symm)
  have hf' : f = b := by_contra (fun h' => hef (uniq e f he hf hb h'))
  exact hf'.trans ((by_contra (fun h' => heg (uniq e g he hg hb h')) : g = b).symm)

variable [Fintype V]

set_option maxHeartbeats 1200000 in
theorem Elected.safe (he : Elected h H C l) (hc : CentersOK h H) :
    ∃ (exit : T.Group D G → T.KeptV D) (root : T.Group D G → T.PiecePoint D G site)
        (F : Woods root) (g : Place C F → ℕ),
      ExitRead I (A,vs,w,l) T D G site exit root ∧ Shows I (A,vs,w,l) F ∧
      Depart C exit ∧ Labelled.noBridge (src C F) (dst C F exit) ∧
      ∀ e, g (dst C F exit e) < g (src C F e) := by
  let B := h.trunk.regrade
  let s := H.network.site
  let endMark := B.mark s H.ends
  let b := base (B:=B) (s:=s) (d:=d)
  have hn := B.prefixProperty s endMark b kind
  have ha := B.entrances s endMark b kind
  let f := C.rank B.depth
  have hf := C.link_decreases ha B.depth
  obtain ⟨exit,hx,hh,hlt⟩ := (Pieces.stars C).exits hn ha f hf
  obtain ⟨root,hr⟩ := he.rooted hc hx
  obtain ⟨F,hF⟩ := build_forest h hr
  obtain ⟨g,hg,hd⟩ := F.descending (pin C) (C.fromVirtual (Pieces.real C)) exit f (by
    intro e; rw [pin_group]; exact hlt e)
  have hs : B.complete b kind := standard
  have hb := expanded_noBridge (Choice.covered (B:=B) (site:=s) (atEnd:=endMark) (base:=b)
    (kind:=kind) C hs) (Pieces.real C) (F.attached (pin C) _ _ exit
      (Pieces.stars C).index (pin_group C) hh)
  refine ⟨exit,root,F,g,hr,hF,hx,hb,?_⟩
  rintro ((v|e)|j)
  · exact hg (B.parent v.val) v.val (C.parent_decreases B.depth (B.down _ v.property)
      (fun _ h => Links.Tree.closed h (B.parent_step _)))
  · exact hg _ _ (hf e.val)
  exact hd j

end
end Poly.Layout.Mark
