import Poly.RemoteFixMask

/-! # Reading the corrected mask as a simultaneous batch restoration -/
namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical

open Poly.Kernel Gap.Labelled Gap.Circle.Stem
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r k : C.Piece}
    {v : Fin n} {S : List ℕ} {T : Rows} {P : Fin n → Finset X.Wire}
    {L : ∀ k, Option (X.Pivot k)}

variable {h : Recorded d C} {hw : Written d C X w}

variable {ho : Downward X} {hL : Oriented h hw r S L} {p : Coupling.Law (List Bool)}
    {Q : Rows} {l : X.Pivot k}

open Poly.Weave.Hybrid

theorem at_index (j : Job) (w : Solution) (S : List ℕ) (Q : Rows)
    (x : List Bool) (i : (graph j.1 w.1).Edge) :
    (mask j w S Q x).getD i.val false =
      corrected (graph j.1 w.1) j.1.2 (dropTable j w) S Q x i.val := by
  rw [List.getD_eq_getElem _ _ (by rw [mask_length];exact i.isLt)]
  simp only [mask,Outer.indices,List.getElem_map,List.getElem_range]

noncomputable def bitFamily (h : Recorded d C) (hw : Written d C X w)
    (r : C.Piece) (S : List ℕ) (Q : Rows) (p : Coupling.Law (List Bool))
    (k : C.Piece) (i : Idx p) (e : X.Wire) :=
  fill (graph (graphInput G,d) w.1) d (dropTable (job d C r) w) S Q
    (state p i) (name d C k) ((encoding h hw).idx e).val

theorem corrected_at (h : Recorded d C) (hw : Written d C X w)
    (R : Rows) (S : List ℕ) (Q : Rows) (x : List Bool) (e : X.Wire) :
    let H := graph (graphInput G,d) w.1
    let i := ((encoding h hw).idx e).val
    corrected H d R S Q x i =
      if C.owner (X.a e) = C.owner (X.b e) then
        fill H d R S Q x (name d C (C.owner (X.a e))) i else x.getD i false := by
  intro H i
  have he : H.endsN i = ((Physical.first X e).val,(Physical.second X e).val) :=
    (H.endsN_eq ((encoding h hw).idx e).isLt).trans ((encoding h hw).ends e)
  simp only [corrected,he,← name_owner h,beq_iff_eq,(name_inj h).eq_iff]
  rcases sides X e with ⟨ha,hb⟩|⟨ha,hb⟩ <;> rw [ha,hb]
  by_cases hx : C.owner (X.a e) = C.owner (X.b e)
  · rw [ite_eq_left hx.symm,ite_eq_left hx,← hx]
  rw [ite_eq_right (Ne.symm hx),ite_eq_right hx]

theorem read_mask (h : Recorded d C) (hw : Written d C X w)
    (r : C.Piece) (S : List ℕ) (Q : Rows) (p : Coupling.Law (List Bool)) (i : Idx p) :
    (fun e => (mask (job d C r) w S Q (state p i)).getD ((encoding h hw).idx e).val false) =
      Batch.restore (X:=X) ((encoding h hw).row p) (bitFamily h hw r S Q p) i := by
  funext e
  exact (at_index (job d C r) w S Q (state p i) ((encoding h hw).idx e)).trans
    (corrected_at h hw (dropTable (job d C r) w) S Q (state p i) e)

end Poly.Layout.Physical.Remote
