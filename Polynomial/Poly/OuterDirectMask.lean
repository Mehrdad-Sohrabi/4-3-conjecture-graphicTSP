import Poly.OuterDirectMachine

/-! # Parity readback, with no simplicity assumption on the wiring -/

namespace Poly.Outer.Direct
open GraphicTSP GraphicTSP.Input Finset Gap Gap.Assembly
open Poly.Coupling Poly.Coupling.Stack Poly.Kernel Poly.Repair
variable {n : ℕ} {G : SimpleGraph (Fin n)} {F : Type} [Fintype F] {a b : F → Fin n}
  {H : MGraph} {d : Outer.Encoding a b H} {z : Outer.Input}

theorem count_charged (hd : ∀ i, d.name i = i.val) (x : List Bool) (i j : Fin n) :
    count H x (i.val,j.val) = charged a b univ (fun e => H.bits x (d.idx e)) i j := by
  let L := (List.range H.edges.length).filter fun k =>
    x.getD k false && uses (H.endsN k) (i.val,j.val)
  have hn : L.Nodup := List.nodup_range.filter _
  change L.length = _
  rw [← List.toFinset_card_of_nodup hn]
  have hm (e : F) : (d.idx e).val ∈ L.toFinset ↔
      H.bits x (d.idx e) = true ∧
      ((a e = i ∧ b e = j) ∨ (a e = j ∧ b e = i)) := by
    simp [L,(d.idx e).isLt,H.endsN_eq (d.idx e).isLt,d.ends,hd,uses,MGraph.bits,Fin.val_inj]
  symm
  refine card_bij (fun e _ => (d.idx e).val) ?_ ?_ ?_
  · intro e he
    exact (hm e).mpr (mem_filter.mp he).2.2
  · exact fun _ _ _ _ he => d.idx.injective (Fin.ext he)
  intro k hk
  have hi : k < H.edges.length :=
    List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hk)).1
  obtain ⟨e,he⟩ := d.idx.surjective ⟨k,hi⟩
  have he' : (d.idx e).val = k := congrArg Fin.val he
  exact ⟨e,mem_filter.mpr ⟨mem_univ _,mem_univ _,(hm e).mp (he'.symm ▸ hk)⟩,he'⟩

theorem bits_mask (G H : MGraph) (x : List Bool) (e : G.Edge) :
    G.bits (mask G H x) e = decide (count H x (G.ends e) % 2 = 1) := by
  simp [MGraph.bits,mask,List.getD_eq_getElem?_getD,e.isLt,MGraph.ends]
  rfl

theorem supports (d : Outer.Encoding a b z.1) (hd : ∀ i, d.name i = i.val)
    (k : Idx (joint z)) {m : Piece (Fin n)} (hr : Reflects a b univ (d.row (joint z) k) m) :
    Supports G (build (ofSimpleGraph G) z) m := by
  refine ⟨_,List.mem_map.mpr ⟨_,(joint z).cells.get_mem k,rfl⟩,?_⟩
  funext e
  rw [bits_mask]
  let i := leftEnd G e
  let j := rightEnd G e
  change decide (count z.1 ((joint z).cells.get k).value (i.val,j.val) % 2 = 1) =
    decide (m i j % 2 = 1)
  rw [count_charged hd]
  have eq (a b : ℕ) (h : Even (a + b)) : decide (b % 2 = 1) = decide (a % 2 = 1) := by
    rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
    have := Nat.even_iff.mp h
    omega
  exact eq _ _ (hr i j)

end Poly.Outer.Direct
