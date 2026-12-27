import Poly.WeaveRoom

/-! # Direct local masks, charging every selected label at its tail -/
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

def localCount (d : Record) (w : Solution) (H : MGraph) (x : List Bool)
    (k i j : ℕ) :=
  ((List.range H.edges.length).filter fun e =>
    leader d (directed d w (H.endsN e)).1 == k &&
    x.getD e false && uses (H.endsN e) (i,j)).length

def copies (d : Record) (w : Solution) (H : MGraph) (x : List Bool) (k : ℕ) :=
  (List.range (order d)).map fun i =>
    (List.range (order d)).map (localCount d w H x k i)

abbrev PlanBits := ((Record × Solution) × MGraph) × List Bool
abbrev EBits := encPair (encPair (encPair ERecord ESol) encMGraph) Program.EB

theorem copies_time : ComputableInPolyTime (fun z : PlanBits × ℕ =>
    copies z.1.1.1.1 z.1.1.1.2 z.1.1.2 z.1.2 z.2) (encPair EBits encUnary) ER := by
  unfold copies localCount uses MGraph.endsN EBits Program.EB ER EL ESol
  polytime

theorem tail_name (h : Recorded d C) (hw : Written d C X w) (ho : Downward X)
    (e : X.Wire) :
    leader d (directed d w (serial X e)).1 = name d C (C.owner (X.a e)) := by
  rcases e with a|a
  · have he : C.owner a.val.1 = C.owner a.val.2 := (Gap.Contraction.internal.mp a.property.1).2
    rw [Physical.inside]
    change _ = name d C (C.owner a.val.1)
    unfold sorted Physical.directed
    split_ifs <;> simp only [← name_owner h,he]
  rw [Physical.outside,directed_eq h hw ho]
  exact (name_owner h _).symm

private theorem uses_iff (e : X.Wire) (i j : Fin n) :
    uses (serial X e) (i.val,j.val) = true ↔
      ((X.a e = i ∧ X.b e = j) ∨ (X.a e = j ∧ X.b e = i)) := by
  rw [Physical.ends]
  rcases sides X e with ⟨hf,hs⟩|⟨hf,hs⟩ <;>
    simp only [hf,hs,uses,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,Fin.val_inj]
  exact ⟨fun h => Or.symm (h.imp And.symm And.symm),fun h => Or.symm (h.imp And.symm And.symm)⟩

theorem edges_local (h : Recorded d C) (hw : Written d C X w) (ho : Downward X)
    (x : List Bool) (k : C.Piece) (i j : Fin n) :
    localCount d w (graph (graphInput G,d) w.1) x (name d C k) i.val j.val =
    charged X.a X.b (fiber k)
      (fun e => (graph (graphInput G,d) w.1).bits x ((encoding h hw).idx e)) i j := by
  let H := graph (graphInput G,d) w.1
  let l := (List.range H.edges.length).filter fun e =>
    leader d (directed d w (H.endsN e)).1 == name d C k &&
      x.getD e false && uses (H.endsN e) (i.val,j.val)
  let b := (encoding h hw).idx
  have hn : l.Nodup := List.nodup_range.filter _
  change l.length = _
  rw [← List.toFinset_card_of_nodup hn]
  have hm (e : X.Wire) : (b e).val ∈ l.toFinset ↔
      X.a e ∈ fiber k ∧ H.bits x (b e) = true ∧
      ((X.a e = i ∧ X.b e = j) ∨ (X.a e = j ∧ X.b e = i)) := by
    have hu : H.endsN (b e).val = serial X e := (H.endsN_eq (b e).isLt).trans (read_label h hw e)
    have hl : (b e).val < H.edges.length := (b e).isLt
    simp only [l,List.mem_toFinset,List.mem_filter,List.mem_range,hl,true_and,
      hu,tail_name h hw ho,Bool.and_eq_true,beq_iff_eq,
      (name_inj h).eq_iff,MGraph.bits,mem_fiber]
    rw [uses_iff,and_assoc]
    rfl
  symm
  refine card_bij (fun e _ => (b e).val) ?_ ?_ ?_
  · intro e he
    exact (hm e).mpr (mem_filter.mp he).2
  · exact fun _ _ _ _ he => b.injective (Fin.ext he)
  intro a ha
  have hi : a < H.edges.length :=
    List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp ha)).1
  obtain ⟨e,he⟩ := b.surjective ⟨a,hi⟩
  have he' : (b e).val = a := congrArg Fin.val he
  exact ⟨e,mem_filter.mpr ⟨mem_univ _,(hm e).mp (he'.symm ▸ ha)⟩,he'⟩

end Poly.Weave.Hybrid
