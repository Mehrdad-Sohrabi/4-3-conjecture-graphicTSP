import Poly.RemoteRunOrient

/-! # Indexed endpoints after all selected changes of source -/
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

theorem marks (h : Recorded d C) (hw : Written d C X w) (ho : Downward X)
    (e : X.Wire) (v : Fin n) :
    ((encoding h hw).idx e).val ∈ row (dropTable (job d C r) w) v.val ↔
      e ∈ X.outs (C.owner v) ∧ X.a e = v := by
  rw [at_site h hw (ho (C.owner v)) (mem_fiber.mpr rfl)]
  constructor
  · rintro ⟨f,hf,ha,he⟩
    have : f = e := (encoding h hw).idx.injective (Fin.ext he)
    subst f
    exact ⟨hf,ha⟩
  exact fun ⟨he,ha⟩ => ⟨e,he,ha,rfl⟩

theorem moved_tail (ho : Downward X) (hL : Oriented h hw r S L) (e : X.Wire) :
    move d (dropTable (job d C r) w) S ((encoding h hw).idx e).val (X.a e).val =
      (Batch.source L e).val := by
  let k := C.owner (X.a e)
  simp only [move,Bool.and_eq_true,List.contains_iff_mem,marks h hw ho,and_true,←name_owner h,
    hL.marked]
  by_cases he : e ∈ X.outs k
  · rw [Batch.out L he]
    change (if (L k).isSome = true ∧ e ∈ X.outs k then _ else _) = _
    cases hl : L k with
    | none => simp
    | some l =>
      simp only [Option.isSome_some,true_and,ite_eq_left he]
      exact (hL.located hl).left
  have hi : part C.packing (X.a e) = part C.packing (X.b e) := by
    by_contra hc
    exact he (mem_filter.mpr ⟨mem_univ _,mem_fiber.mpr rfl,fun hb => hc (mem_fiber.mp hb).symm⟩)
  rw [ite_eq_right (fun hh => he hh.2),(Batch.valid L).fixed e hi]

theorem fixed_head (ho : Downward X) (_hL : Oriented h hw r S L) (e : X.Wire) :
    move d (dropTable (job d C r) w) S ((encoding h hw).idx e).val (X.b e).val =
      (X.b e).val := by
  simp only [move,Bool.and_eq_true,List.contains_iff_mem,marks h hw ho,(X.physical e).ne,
    and_false,ite_false]

noncomputable def left (L : ∀ k, Option (X.Pivot k)) (e : X.Wire) :=
  if X.a e < X.b e then Batch.source L e else X.b e

noncomputable def right (L : ∀ k, Option (X.Pivot k)) (e : X.Wire) :=
  if X.a e < X.b e then X.b e else Batch.source L e

theorem same (L : ∀ k, Option (X.Pivot k)) :
    SameEdges (Batch.source L) X.b (left L) (right L) := by
  intro e
  unfold left right
  split <;> simp

theorem pair (ho : Downward X) (hL : Oriented h hw r S L) (e : X.Wire) :
    let f := move d (dropTable (job d C r) w) S ((encoding h hw).idx e).val
    (f (Physical.first X e).val, f (Physical.second X e).val) =
      ((left L e).val,(right L e).val) := by
  dsimp only [Physical.first,Physical.second,left,right]
  split <;> rw [moved_tail ho hL,fixed_head ho hL]

end Poly.Layout.Physical.Remote
