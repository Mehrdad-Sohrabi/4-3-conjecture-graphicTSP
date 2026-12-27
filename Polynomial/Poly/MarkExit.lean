import Poly.MarkReversed

/-! # Reading the exit edge of every oriented virtual star -/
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

abbrev Depart (C : Coupon h H d) (exit : T.Group D G → T.KeptV D) :=
  ∀ i, C.Exit ((Pieces.stars C).part i) (H.hub i) (exit i)

structure ExitRead {V K : Type} (I : V → ℕ) (p : Batch) (T : Links.Tree V)
    (D : V → Prop) (G : SimpleGraph V) (site : V → V → K)
    (exit : T.Group D G → T.KeptV D) (root : T.Group D G → T.PiecePoint D G site) : Prop where
  here : ∀ i, (root i).fst = i
  edge : ∀ i, G.Adj (exit i).val (root i).snd.val
  showAt : ∀ x : T.Remote D, let i := T.group D G x
    leave p (I x.val) = (I (exit i).val,I (root i).snd.val)

variable [Fintype V]

theorem same_leave (h : Carved I vs A G w T D) (x y : T.Remote D)
    (he : T.group D G x = T.group D G y) (l : Slate) :
    leave (A,vs,w,l) (I x.val) = leave (A,vs,w,l) (I y.val) := by
  simp only [leave,reversed,region,home,same_region h x y he,h.congr x y he]

theorem Elected.exit_read (he : Elected h H C l) (hc : CentersOK h H)
    {exit : T.Group D G → T.KeptV D} (hx : Depart C exit) (x : T.Remote D) :
    let i := T.group D G x
    ∃ z : T.PiecePoint D G site, z.fst = i ∧ G.Adj (exit i).val z.snd.val ∧
      leave (A,vs,w,l) (I x.val) = (I (exit i).val,I z.snd.val) := by
  let i := T.group D G x
  let p : Batch := (A,vs,w,l)
  by_cases hr : ∃ z, z ∈ reversed p (I x.val)
  · have hh := head_witness (home p (I x.val)) hr
    obtain ⟨f,hi,ht,hz⟩ := (he.outward x _).mp hh
    have hef : f.val ∈ (Pieces.stars C).part i := by
      rw [←show (Pieces.stars C).index f = i from hi]
      exact (Pieces.stars C).mem f
    have hm : C.head f.val = exit i := by
      rcases (hx i).routes _ hef with hm|⟨g,hg,hu,_⟩
      · exact hm
      have hu' := ht.trans ((congrArg H.hub hi).trans hu.symm)
      exact ((C.outside f.val).1 (hu' ▸ C.inside f.val)).elim
    have hy := ((in_order C f).resolve_left
      (fun h' => (Pieces.label C f).property.2.2 (h'.1.symm.trans ht))).2
    refine ⟨tooth (h:=h) H (Pieces.label C f),hi,?_,?_⟩
    · rw [←hm,hy]; exact (Pieces.label C f).property.2.1
    rw [←hm]; exact hz.symm
  have hh : exit i = H.hub i := by
    rcases (hx i).chosen with hy|⟨e,he',ht,_⟩
    · exact hy
    obtain ⟨hv,hi⟩ := (mem_filter.mp he').2
    let f : Spoke C := ⟨e,hv⟩
    have ha := ht.trans (congrArg H.hub hi.symm)
    exact (hr ⟨_,(he.outward x _).mpr ⟨f,hi,ha,rfl⟩⟩).elim
  have hem : reversed p (I x.val) = [] := by
    cases hl : reversed p (I x.val) with
    | nil => rfl
    | cons z t => exact (hr ⟨z,hl.symm ▸ List.mem_cons_self⟩).elim
  refine ⟨foot (h:=h) H i,rfl,?_,?_⟩
  · rw [hh]; exact H.attached i
  rw [hh,leave,hem]
  exact hc x

theorem Elected.rooted (he : Elected h H C l) (hc : CentersOK h H)
    {exit : T.Group D G → T.KeptV D} (hx : Depart C exit) :
    ∃ root, ExitRead I (A,vs,w,l) T D G site exit root := by
  have req (i : T.Group D G) : ∃ z : T.PiecePoint D G site, z.fst = i ∧
      G.Adj (exit i).val z.snd.val ∧ ∀ x : T.Remote D, T.group D G x = i →
        leave (A,vs,w,l) (I x.val) = (I (exit i).val,I z.snd.val) := by
    obtain ⟨v,hw,rfl⟩ := (T.pieces D G site).inhabited i
    let y : T.Remote D := ⟨v,hw⟩
    obtain ⟨z,hz,ha,heq⟩ := he.exit_read hc hx y
    exact ⟨z,hz,ha,fun x hh => (same_leave h x y hh l).trans heq⟩
  choose root hr ha hs using req
  exact ⟨root,hr,ha,fun x => hs _ x rfl⟩

end
end Poly.Layout.Mark
