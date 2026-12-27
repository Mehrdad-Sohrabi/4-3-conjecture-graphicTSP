import Poly.PruneLocalData
import Poly.PruneLocalStrong

namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical
open Poly.Weave
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r k : C.Piece}
    {v : Fin n} {S : List ℕ} {T : Rows} {P : Fin n → Finset X.Wire}
    {L : ∀ k, Option (X.Pivot k)}
variable {h : Recorded d C} {hw : Written d C X w} {D : List ℕ}


variable {f : TrimTest} {s : Trio}

theorem pruneOptions_iff (h : Recorded d C) :
    s ∈ pruneOptions f (job d C r) w (name d C k) ↔
    let H := room (graphInput G,d) (name d C k)
    s ∈ skips3 H ∧ Cut.Strong (cut3 H s) 2 ∧
      f (job d C r) w (name d C k) (localDrop (job d C r) w (name d C k) s) = true := by
  simp only [pruneOptions,job,List.mem_filter,Bool.and_eq_true,
    pruneStrong_iff (prune_wf (room_inside h k).wf s)]

theorem pruneNames_iff (h : Recorded d C) (hw : Written d C X w) :
    name d C k ∈ pruneNames f (job d C r) w ↔ Leaves d C w r k ∧ ¬ C.circlePart k ∧
      3 ≤ (activeVertices X k).card ∧ CanPrune f d C w r k := by
  have hn (L : List Trio) : (¬ L = []) ↔ ∃ x, x ∈ L := by cases L <;> simp
  rw [pruneNames,List.mem_filter,pruneEligible_iff h hw,Bool.not_eq_true',← Bool.not_eq_true,
    List.isEmpty_iff,hn]
  simp only [pruneOptions_iff h,CanPrune,and_assoc]
  <;> rfl

theorem prune_named (h : Recorded d C) {i : ℕ}
    (hi : i ∈ pruneNames f (job d C r) w) : ∃ k, name d C k = i := by
  apply (mem_pieces h).mp
  exact (List.mem_filter.mp (List.mem_filter.mp (List.mem_filter.mp
    (List.mem_filter.mp hi).1).1).1).1

theorem localDrop_iff (h : Recorded d C) (hw : Written d C X w) (e : X.Wire) :
    ((encoding h hw).idx e).val ∈ localDrop (job d C r) w (name d C k) s ↔
      let H := room (graphInput G,d) (name d C k)
      let u := ((Physical.first X e).val,(Physical.second X e).val)
      u ∈ H.edges ∧ u ∉ (cut3 H s).edges := by
  let H := graph (graphInput G,d) w.1
  let i := (encoding h hw).idx e
  have he : H.endsN i.val = ((Physical.first X e).val,(Physical.second X e).val) :=
    (H.endsN_eq i.isLt).trans ((encoding h hw).ends e)
  unfold H i at he
  simp only [localDrop,job,Outer.indices,List.mem_filter,List.mem_range,
    Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,List.contains_iff_mem,he,((encoding h hw).idx e).isLt,true_and]

theorem localDrop_inside (h : Recorded d C) (hw : Written d C X w) {e : X.Wire}
    (he : ((encoding h hw).idx e).val ∈ localDrop (job d C r) w (name d C k) s) :
    C.owner (X.a e) = k ∧ C.owner (X.b e) = k := by
  have hh := ((localDrop_iff h hw e).mp he).1
  obtain ⟨_,ha,hb,_⟩ := (in_room h k _ _).mp hh
  rcases sides X e with ⟨a,b⟩|⟨a,b⟩ <;> rw [a] at ha <;> rw [b] at hb
  · exact ⟨mem_fiber.mp ha,mem_fiber.mp hb⟩
  exact ⟨mem_fiber.mp hb,mem_fiber.mp ha⟩

end Poly.Layout.Physical.Remote
