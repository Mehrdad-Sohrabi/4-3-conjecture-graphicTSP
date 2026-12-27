import Poly.WeaveCopy

/-! # Adding the local physical parities, including unmaterialized direct matrices -/
namespace Poly.Weave.Hybrid
open Poly.Block Poly.Block.Matrix Poly.Repair Poly.Trim Poly.Layout GraphicTSP GraphicTSP.Input
open GraphicTSP.Search GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Gap Gap.Ear Gap.Contraction Finset
open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {n : ℕ} {G : SimpleGraph (Fin n)} {d : Record} {C : Cover G}
  {k r : C.Piece} {X : Wiring C.packing G} {w : Layout.Dispatch.Solution}
open Poly.Layout.Physical Poly.Layout.Dispatch Poly.Outer.Direct Poly.Kernel
open Gap.Labelled Gap.Assembly Gap.Accounts

theorem read_copies (h : Recorded d C) (hw : Written d C X w) (ho : Downward X)
    (U : List ℕ) (x : List Bool) (k : C.Piece) (i j : Fin n) :
    let H := graph (graphInput G,d) w.1
    let y := change H (table d H U) x
    tourMatrix n (copies d w H y (name d C k)) i j =
      charged X.a X.b (fiber k)
        (swap (family d X U) (fun e => H.bits x ((encoding h hw).idx e))) i j := by
  intro H y
  have ht : Descent (encoding h hw) (table d H U) (family d X U) :=
    Physical.descent h (fun _ => rfl) U
  have hs : (fun e => H.bits y ((encoding h hw).idx e)) =
      swap (family d X U) (fun e => H.bits x ((encoding h hw).idx e)) :=
    funext (ht.read x)
  rw [← hs,← edges_local h hw ho]
  simp [H,copies,tourMatrix,matrixEntry,order_eq h,i.isLt,j.isLt]

def merge (d : Record) (f : ℕ → Rows) := Block.Pieces.add (order d) ((pieces d).map f)

theorem merge_entry (h : Recorded d C) (f : ℕ → Rows) :
    tourMatrix n (merge d f) =
      total (fun k => tourMatrix n (f (name d C k))) := by
  let idx (k : C.Piece) : Fin (pieces d).length :=
    ⟨_, List.idxOf_lt_length_of_mem (name_mem h k)⟩
  have get (k : C.Piece) : (pieces d).get (idx k) = name d C k :=
    List.getElem_idxOf _
  have hb : Function.Bijective idx := by
    constructor
    · intro a b he
      apply name_inj h
      rw [← get a,← get b,he]
    intro a
    obtain ⟨k,hk⟩ := (mem_pieces h).mp ((pieces d).get_mem a)
    exact ⟨k,(pieces_valid h).1.get_inj_iff.mp ((get k).trans hk)⟩
  let e : C.Piece ≃ Fin ((pieces d).map f).length :=
    (Equiv.ofBijective idx hb).trans (finCongr (by simp))
  have he (k) : ((pieces d).map f).get (e k) = f (name d C k) := by
    rw [List.get_eq_getElem,List.getElem_map,← get k]
    rfl
  rw [merge,order_eq h,Block.Pieces.sum_eq _ e]
  simp only [he]

theorem mask_correct (h : Recorded d C) (f : ℕ → Rows) (m : C.Piece → Piece (Fin n))
    (he : ∀ k i j, Even (m k i j + tourMatrix n (f (name d C k)) i j)) :
    (ofSimpleGraph G).bits (extract (ofSimpleGraph G) (merge d f)) =
      (ofSimpleGraph G).oddPart ((labels G).mult (total m)) := by
  rw [actual_bits,merge_entry h]
  funext e
  let i := leftEnd G e
  let j := rightEnd G e
  have hp := even_sum (s:=univ) _ (fun k _ => he k i j)
  rw [sum_add_distrib,Nat.even_iff] at hp
  change decide ((∑ k, tourMatrix n (f (name d C k)) i j) % 2 = 1) =
    decide ((∑ k, m k i j) % 2 = 1)
  rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
  omega

end Poly.Weave.Hybrid
