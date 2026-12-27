import Poly.SheetCheck

namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical
open Poly.Weave
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r k : C.Piece}
    {v : Fin n} {S : Finset ↥(fiber k)} {T : Rows} {P : Fin n → Finset X.Wire}
    {L : ∀ k, Option (X.Pivot k)}
variable {h : Recorded d C} {hw : Written d C X w} {D : List ℕ}

namespace Check
variable {Z : Finset (Fin n)} {u : Sheet}

theorem zone_vertex (h : Recorded d C) (k : C.Piece) (x : Fin n) :
    x.val ∈ row (fibers d) (name d C k) ↔ x ∈ fiber k := by
  rw [← (cell h k).2]
  exact mem_elems.symm

theorem ends (h : Recorded d C) (hw : Written d C X w) (e : X.Wire) :
    let H := graph (graphInput G,d) w.1
    let t := H.endsN ((encoding h hw).idx e).val
    t = ((X.a e).val,(X.b e).val) ∨ t = ((X.b e).val,(X.a e).val) := by
  dsimp only
  rw [MGraph.endsN_eq ((encoding h hw).idx e).isLt]
  exact (tape h hw).ends e

theorem side_iff (h : Recorded d C) (hw : Written d C X w)
    (hz : ∀ v : Fin n, v.val ∈ u.1.1 ↔ v ∈ Z) (x : Fin n) (e : X.Wire) :
    side u.1.1 x.val ((graph (graphInput G,d) w.1).endsN ((encoding h hw).idx e).val) = true ↔
      OuterSite X.a X.b Z e x := by
  rcases ends h hw e with he|he <;> rw [he] <;>
    simp only [side,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,Fin.val_inj,Bool.not_eq_true',
      ←Bool.not_eq_true,List.contains_iff_mem,hz,OuterSite] <;> tauto

theorem crossing_iff (h : Recorded d C) (hw : Written d C X w)
    (hz : ∀ v : Fin n, v.val ∈ u.1.1 ↔ v ∈ Z) (e : X.Wire) :
    crossing (row (fibers d) (name d C k)) u.1.1
      ((graph (graphInput G,d) w.1).endsN ((encoding h hw).idx e).val) = true ↔
      e ∈ Accounts.crosses X.a X.b (fiber k) Z := by
  have ht (x y : Bool) : (x != y) = true ↔ ¬ (x = true ↔ y = true) := by cases x <;> cases y <;> decide
  rcases ends h hw e with he|he <;> rw [he] <;>
    simp only [crossing,Bool.and_eq_true,ht,
      List.contains_iff_mem,hz,zone_vertex h,Accounts.crosses,mem_filter,mem_univ,true_and] <;> tauto

theorem clear_iff (h : Recorded d C) (hw : Written d C X w)
    (hz : ∀ v : Fin n, v.val ∈ u.1.1 ↔ v ∈ Z) (e : X.Wire) :
    clear u.1.1 D ((encoding h hw).idx e).val
      ((graph (graphInput G,d) w.1).endsN ((encoding h hw).idx e).val) = true ↔
      (X.a e ∈ Z ∨ X.b e ∈ Z → ((encoding h hw).idx e).val ∉ D) := by
  rcases ends h hw e with he|he <;> rw [he] <;>
    simp only [clear,Bool.or_eq_true,Bool.not_eq_true',← Bool.not_eq_true,
      List.contains_iff_mem,hz] <;> tauto

end Check
end Poly.Layout.Physical.Remote
