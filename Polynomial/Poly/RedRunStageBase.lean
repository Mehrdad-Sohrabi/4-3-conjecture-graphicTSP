import Poly.RedRunStageLeaf
import Poly.RedRunStageSupport

/-! # A slot for using the entire leaf and the original wiring -/
namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime Gap.Links Gap.Labelled Gap.Circle.Stem
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r k : C.Piece}
    {v : Fin n} {S : List ℕ} {T : Rows} {P : Fin n → Finset X.Wire}
    {p q c x : ↥(fiber k)} {s : Weave.Trio}
open Poly.Kernel Poly.Outer.Direct Poly.Weave Poly.Repair ArmPay Gap.Source Gap.Slots Gap.Shore


def keepStage (H : MGraph) : Trio :=
  (H.edges.length,H.edges.length,H.edges.length)

theorem stage_whole (h : Recorded d C) (k : C.Piece) :
    subGraph d C k (keepStage (room (graphInput G,d) (name d C k))) = Contraction.inside k := by
  apply le_antisymm (sub_le h k _)
  intro u v hx
  have hn := (List.idxOf_lt_length_of_mem (Thin.key_mem h hx)).ne
  exact (Thin.retained h _ hx).mpr ⟨hn,hn,hn⟩

theorem stage_drop (j : Job) (w : Solution) (i : ℕ) :
    localDrop j w i (keepStage (room j.1 i)) = [] := by
  let H := room j.1 i
  have he : cut3 H (keepStage H) = H := by
    unfold cut3
    have h' : (H.edges.filter fun e =>
        let i := H.edges.idxOf e
        i != (keepStage H).1 && i != (keepStage H).2.1 && i != (keepStage H).2.2) = H.edges := by
      apply List.filter_eq_self.mpr
      intro e he
      simp [keepStage,(List.idxOf_lt_length_of_mem he).ne]
    rw [h']
  unfold localDrop
  change (Outer.indices (graph j.1 w.1)).filter (fun u =>
    H.edges.contains ((graph j.1 w.1).endsN u) &&
    !(cut3 H (keepStage H)).edges.contains ((graph j.1 w.1).endsN u)) = []
  rw [he]
  simp

theorem stage_slot (h : Recorded d C) (hw : Written d C X w) (ho : Downward X)
    (r k : C.Piece) (s : Trio) :
    let D := localDrop (job d C r) w (name d C k) s
    let H := Outer.Pruned.shrink (graph (graphInput G,d) w.1) D
    let vs := row (fibers d) (name d C k)
    (∀ i : ↥(fiber k), i.val.val < H.verts.length) ∧
    (∀ i : ↥(fiber k), i.val.val ∈ vs) := by
  intro D H vs
  have hd := liveTape h hw D
  have he : H.verts.length = n := by unfold H;rw [hd.verts];simp
  exact ⟨fun i => by rw [he];exact i.val.isLt,
    fun i => (liveFits h hw ho k D).names.mem.mpr i.property⟩

theorem stage_installed (s : List ℕ) {i j k l : ℕ}
    (hi : i ∈ s) (hj : j ∈ s) (hk : k ∈ s) (hl : l ∈ s) :
    (i,j,k,l) ∈ Mandate.Staged.stages s := by
  exact List.mem_flatMap.mpr ⟨i,hi,List.mem_map.mpr ⟨_,List.mem_flatMap.mpr ⟨j,hj,
    List.mem_flatMap.mpr ⟨k,hk,List.mem_map.mpr ⟨l,hl,rfl⟩⟩⟩,rfl⟩⟩

end Poly.Layout.Physical.Remote
