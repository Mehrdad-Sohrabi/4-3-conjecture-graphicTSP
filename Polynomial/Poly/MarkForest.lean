import Poly.MarkIsland

/-! # Correctness of the simultaneous interior forest including unused components -/
namespace Poly.Layout.Mark
open Trim Gap Gap.Links GraphicTSP GraphicTSP.PolyTime Ballot
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical
variable {V : Type} {I : V → ℕ} {vs : List ℕ} {A : Rows} {G : SimpleGraph V}
    {w : Wood} {T : Links.Tree V} {D : V → Prop} {K : Type} {site : V → V → K}
    {a : Rows} {d : T.KeptV D}
open Finset
noncomputable section

variable {exit : T.Group D G → T.KeptV D} {root : T.Group D G → T.PiecePoint D G site} {l : Slate}
    {p : Batch}


abbrev Woods (root : T.Group D G → T.PiecePoint D G site) :=
  Expansion.Forest (fun z : T.PiecePoint D G site => z.fst) root (T.pieces D G site).adjacent

def Shows (I : V → ℕ) (p : Batch) (F : Woods root) :=
  ∀ z, codeAt I (F.parent z) = parent p (codeAt I z) ∧
    (z = root z.fst → F.parent z = z)

def level (p : Batch) (I : V → ℕ) (z : T.PiecePoint D G site) :=
  Growth.rank (settings p (codeAt I z)) (codeAt I z)

variable [Fintype V] (h : Carved I vs A G w T D)
    (hr : ExitRead I (A,vs,w,l) T D G site exit root)
include h hr

theorem inner_parent (z : T.PiecePoint D G site) (hz : z ≠ root z.fst) :
    let p : Batch := (A,vs,w,l)
    ∃ y : T.PiecePoint D G site,
      y.fst = z.fst ∧ G.Adj z.snd.val y.snd.val ∧
      codeAt I y = parent p (codeAt I z) ∧ level p I y < level p I z := by
  obtain ⟨x,rfl⟩ := T.represent D G site z
  let i := T.group D G x
  let a : Island T D G site i := ⟨x.val,x.property,rfl⟩
  have hn : a ≠ rootPoint root hr.here i := by
    intro he
    exact hz (codeAt_inj h.graph.inj (congrArg (fun b : Island T D G site i => I b.val) he))
  obtain ⟨b,hb,ha,hl,_⟩ := (island_fit h hr x).back hn
  let y : T.PiecePoint D G site := ⟨i,b⟩
  intro p
  refine ⟨y,rfl,ha,hb,?_⟩
  change level (A,vs,w,l) I y < level (A,vs,w,l) I (T.embed D G site x)
  rw [level,settings_agree h y (T.embed D G site x) rfl]
  exact hl

theorem build_forest : ∃ F : Woods root, Shows I (A,vs,w,l) F := by
  let p : Batch := (A,vs,w,l)
  have localStep (z : T.PiecePoint D G site) :
      ∃ y : T.PiecePoint D G site, y.fst = z.fst ∧ codeAt I y = parent p (codeAt I z) ∧
        (z = root z.fst → y = z) ∧
        (z ≠ root z.fst → G.Adj z.snd.val y.snd.val ∧ level p I y < level p I z) := by
    by_cases hz : z = root z.fst
    · have he : codeAt I z = (leave p (codeAt I z)).2 := by
        rw [show leave p (codeAt I z) = _ from hr.matches z]
        exact congrArg (codeAt I) hz
      refine ⟨z,rfl,?_,fun _ => rfl,fun hn => (hn hz).elim⟩
      exact (ite_eq_left (show (codeAt I z == (settings p (codeAt I z)).1.2.2) = true
        from beq_iff_eq.mpr he)).symm
    obtain ⟨y,hi,ha,hy,hl⟩ := inner_parent h hr z hz
    exact ⟨y,hi,hy,fun hh => (hz hh).elim,fun _ => ⟨ha,hl⟩⟩
  choose par hi hp hf hs using localStep
  refine ⟨⟨par,level p I,hi,fun z hn => ⟨⟨(hi z).symm,(hs z hn).1⟩,(hs z hn).2⟩⟩,
    fun z => ⟨hp z,hf z⟩⟩

end
end Poly.Layout.Mark
