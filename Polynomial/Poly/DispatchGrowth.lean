import Poly.DispatchMarked
import Poly.MarkTrace

/-! # The complete layout algorithm given the marked-edge extension -/
namespace Poly.Layout.Dispatch
open Trim Gap Gap.Contraction Gap.Links GraphicTSP GraphicTSP.PolyTime Finset Gap.Ear Gap.Ear.Wiring
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical
attribute [local instance 2500] SetLike.instFintype

abbrev Grow := Input → Result → Table
abbrev Levels := Record → Table → List ℕ

def marked (f : Grow) (g : Levels) (u : InputS) : Answer :=
  let l := f u.2.1 (run u.1 u.2)
  (Mark.starts l, l.map Prod.fst, g u.2.1.2 l, (0,0))

def construct (f : Grow) (g : Levels) := wiring (combine (marked f g))

variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
    {o : C.Piece} {f : Grow} {g : Levels}

theorem construct_time
    (hf : ComputableInPolyTime (fun p : Input × Result => f p.1 p.2) (encPair EI EX) ET)
    (hg : ComputableInPolyTime (fun p : Record × Table => g p.1 p.2) (encPair ERecord ET) EL) :
    ComputableInPolyTime (construct f g) EJob ESol := by
  apply wiring_time
  apply combine_time
  have hx := (snd EP ES).fst'
  have hm := hf.comp (hx.prod run_time)
  have he : ComputableInPolyTime (fun l : Table => l.map Prod.fst) ET EE := by
    unfold ET EE EP
    polytime
  exact (Mark.starts_time hm).prod ((he.comp hm).prod
    ((hg.comp (hx.snd'.prod hm)).prod (const (0,0))))

def Grows (f : Grow) (g : Levels) (d : Record) (C : Cover G) (o : C.Piece) :=
  ∀ {hint : Pair} {x r : C.Piece} {s : List ℕ} {q : Result}
    {W J : Type} [Fintype W] [Fintype J] {P : PlanFor hint d C o r q.1}
    {Y : Layer.Frame P W J},
    Framed hint d C o x s q.1 → q.2.1 = name d C r → Mark.Encodes d q Y →
    let l := f (graphInput G,d) q
    let a := fun i => (g d l).getD (name d C i) 0
    ∃ F, Sprout.Extra Y (Mark.numbering d C) (canExtend C) (partSet d C (Mark.starts l)) F a ∧
      Sprout.Closed Y (Mark.numbering d C) (canExtend C) F a ∧
      ∀ e, e ∈ F ↔ code e ∈ l.map Prod.fst

theorem marked_correct (h : Recorded d C) (hg : TwoConnected G) (hn : 3 ≤ Fintype.card (Fin n))
    (hall : Grows f g d C o) : HandlesMarked (marked f g) d C o := by
  intro s b x ha _ _ p z hy hm
  let q := run z p
  have hs : Prepared z d C o x s q := hy.prepared
  obtain ⟨r,he,hr,hx,P,W,J,iw,ij,Y,⟨N⟩,hc⟩ := Mark.protected_stage h hs hm
  obtain ⟨F,hext,hcl,hkeys⟩ := hall (q:=q) (Y:=Y) hs.spec he hc
  obtain ⟨u,hD,_⟩ := hs.spec.center
  have hb : book d C b (partSet d C q.1.1) = divide z d G C q.1.1 := book_get h b (parcel p)
  have hh := marked_step h hg hn hb hs.spec.privateSet hD (mt in_decode.mp ha.2.1)
    ha.2.2.1 ha.2.2.2 hr hx hs.spec.respects N hext hcl
  refine ⟨F,hkeys,?_⟩
  change SettledStep C o (partSet d C s) (partSet d C (parcel p))
    (partSet d C (marked f g (z,p)).1) F (book d C b) (book d C (register p (0,0) b))
      (fun i => localRank (marked f g (z,p)) (name d C i))
  rw [empty_register]
  exact hh

theorem construct_correct (h : Recorded d C) (hg : TwoConnected G) (hn : 3 ≤ Fintype.card (Fin n))
    (hall : Grows f g d C o) : Complete d C o (construct f g (job d C o)) :=
  assembled h hg hn (combined h hg hn (marked_correct h hg hn hall))

end Poly.Layout.Dispatch
