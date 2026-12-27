import Poly.WeaveRoom

/-! # Selecting a reserve from descending physical labels -/
namespace Poly.Weave
open Poly.Block Poly.Block.Matrix Poly.Repair Poly.Trim Poly.Layout GraphicTSP GraphicTSP.Input
open GraphicTSP.Search GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Gap Gap.Ear Gap.Contraction Finset
open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {n : ℕ} {G : SimpleGraph (Fin n)} {d : Record} {C : Cover G}
  {k r : C.Piece} {X : Wiring C.packing G} {w : Layout.Dispatch.Solution}
open Poly.Layout.Physical Poly.Layout.Dispatch
abbrev Desk := (Layout.Input × Solution) × ℕ
abbrev EDesk := encPair EBookInput encUnary

def firstExit (p : Layout.Input) (w : Solution) (i : ℕ) :=
  (((addresses p w).filter (fun z => (vertices p.2 i).contains z.2.1)).headD (0,0,0)).2

theorem first_time : ComputableInPolyTime (fun a : Desk => firstExit a.1.1 a.1.2 a.2)
    EDesk Layout.EP := by
  have hp := fst EBookInput encUnary
  have hv := row_time (fibers_time.comp hp.fst'.snd') (snd _ _)
  have hx := address_time.comp hp
  have he := ComputableInPolyTime.contains (hv.comp (fst EDesk (encPair encUnary Layout.EP)))
    (snd EDesk (encPair encUnary Layout.EP)).snd'.fst'
  have hh := filterWithInput (test:=fun a : Desk => fun z : ℕ × ℕ × ℕ =>
      (vertices a.1.1.2 a.2).contains z.2.1) hx he
  exact (headD' (0,0,0) hh).snd'

theorem first_exit (h : Recorded d C) (hw : Written d C X w) (ho : Downward X)
    (hk : (leaving X k).Nonempty) :
    ∃ e : ↥X.labels, X.start e ∈ fiber k ∧
      firstExit (graphInput G,d) w (name d C k) = ((X.start e).val,(X.stop e).val) := by
  let l := addresses (graphInput G,d) w
  let s := vertices d (name d C k)
  let ys := l.filter (fun z => s.contains z.2.1)
  obtain ⟨idx,hidx⟩ := addressed h hw ho
  have hv (v : Fin n) : v.val ∈ s ↔ v ∈ fiber k := by
    rw [← (vertex_spec h k).2,mem_elems]
  have hn : ∃ z, z ∈ ys := by
    obtain ⟨e,he⟩ := hk
    refine ⟨_,List.mem_filter.mpr ⟨l.get_mem (idx e),?_⟩⟩
    dsimp only [l]
    rw [hidx]
    exact List.contains_iff_mem.mpr ((hv _).mpr (mem_filter.mp he).2)
  obtain ⟨hm,ht⟩ := List.mem_filter.mp (head_witness (0,0,0) hn)
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hm
  obtain ⟨e,rfl⟩ := idx.surjective i
  refine ⟨e,?_,?_⟩
  · rw [← hi] at ht
    dsimp only [l] at ht
    rw [hidx] at ht
    exact (hv _).mp (List.contains_iff_mem.mp ht)
  exact congrArg Prod.snd (hi.symm.trans (hidx e))

end Poly.Weave
