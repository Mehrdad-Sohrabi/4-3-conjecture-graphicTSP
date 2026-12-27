import Poly.RemoteRunSource

/-! # An encoding of the redirected physical tape with unchanged indices -/
namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r k : C.Piece}
    {v : Fin n} {S : List ℕ} {T : Rows} {P : Fin n → Finset X.Wire}
    {L : ∀ k, Option (X.Pivot k)}

variable {h : Recorded d C} {hw : Written d C X w}

theorem count (j : Job) (w : Solution) (S : List ℕ) :
    (graphOn j w S).edges.length = (graph j.1 w.1).edges.length := by
  simp [graphOn,redirect,Outer.indices]

noncomputable def index (h : Recorded d C) (hw : Written d C X w) (r : C.Piece)
    (S : List ℕ) : X.Wire ≃ (graphOn (job d C r) w S).Edge :=
  (encoding h hw).idx.trans (finCongr (count (job d C r) w S).symm)

theorem ends (ho : Downward X) (hL : Oriented h hw r S L) (e : X.Wire) :
    (graphOn (job d C r) w S).ends (index h hw r S e) =
      ((left L e).val,(right L e).val) := by
  let H := graph (graphInput G,d) w.1
  let i := (encoding h hw).idx e
  let f := move d (dropTable (job d C r) w) S
  have he : H.endsN i.val = ((Physical.first X e).val,(Physical.second X e).val) :=
    (H.endsN_eq i.isLt).trans ((encoding h hw).ends e)
  change (((List.range H.edges.length).map fun j =>
    (f j (H.endsN j).1,f j (H.endsN j).2))[i.val]'(by rw [List.length_map,List.length_range];exact i.isLt)) = _
  rw [List.getElem_map,List.getElem_range,he]
  exact pair ho hL e

noncomputable def code (ho : Downward X) (hL : Oriented h hw r S L) :
    Outer.Encoding (left L) (right L) (graphOn (job d C r) w S) where
  name := (encoding h hw).name
  idx := index h hw r S
  nodup := (encoding h hw).nodup
  vertices := (encoding h hw).vertices
  ends := ends ho hL

theorem rows (ho : Downward X) (hL : Oriented h hw r S L) (p : Coupling.Law (List Bool)) :
    (code ho hL).row p = (encoding h hw).row p := rfl

noncomputable def newTape (ho : Downward X) (hL : Oriented h hw r S L) :
    Mandate.Tape (Batch.source L) X.b (graphOn (job d C r) w S) where
  idx := index h hw r S
  verts := (tape h hw).verts
  ends := by
    intro e
    rw [ends ho hL e]
    rcases same L e with ⟨ha,hb⟩|⟨ha,hb⟩ <;> rw [ha,hb]
    · exact .inl rfl
    exact .inr rfl
  ne := (Batch.valid L).loopless

end Poly.Layout.Physical.Remote
