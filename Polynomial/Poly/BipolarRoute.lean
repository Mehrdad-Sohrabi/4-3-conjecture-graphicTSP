import Poly.BipolarPartition
import Poly.BipolarFrame

/-! # Compute a physical path crossing a prescribed partition of incidences -/
namespace Poly.Layout
open Gap Gap.Contraction Gap.Links Gap.Separation GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime
open Turing.MultiTapeTM ComputableInPolyTime Finset
open scoped Classical
attribute [local instance 2500] SetLike.instFintype

def resolveTurn (p : State × ℕ × Table) := Pathway.route (search (stage p.1),p.2)

theorem resolveTurn_time : ComputableInPolyTime resolveTurn (encPair ES (encPair encUnary ET)) ET :=
  Pathway.route_time.comp (g:=fun p : State × ℕ × Table => (search (stage p.1),p.2))
    (((search_time.comp stage_time).comp (fst _ _)).prod (snd _ _))

theorem request_machine : RunsInPolyTime (encPair ES (encPair encUnary ET)) ET resolveTurn :=
  runsInPolyTime_of_computableInPolyTime resolveTurn_time

variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Trim.Record}
    {s : List ℕ} {o x : C.Piece} {l : Table}

theorem route_spec (h : Trim.Recorded d C) (hg : TwoConnected G)
    (hn : 3 ≤ Fintype.card (Fin n)) (hs : s ⊆ pieces d)
    (hx : name d C x ∈ s) (ho : name d C o ∉ s) :
    let p : State := ((graphInput G,d),name d C o,name d C x,s)
    let f := stage p
    let L := split d C f.1 f.2.1
    let J := edgeCode d C f.1 f.2.1
    ∀ q, q ≠ some none → q ≠ none → Proper L q (fun a => l.contains (J a)) →
      let A := Pathway.setOfLinks J (resolveTurn (p,point d C f.2.1 q,l))
      none ∉ A ∧ Path L A (some none) none ∧
      ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ (L.a a = q ∨ L.b a = q) ∧
        (L.a b = q ∨ L.b b = q) ∧ l.contains (J a) ≠ l.contains (J b) := by
  intro p f L J q ha hb hp
  have hf := stage_spec h hg hn hs hx ho
  exact (hf.model h).cut_turn hf.linked ha hb hp

end Poly.Layout
