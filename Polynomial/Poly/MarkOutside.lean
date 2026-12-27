import Poly.MarkContact

/-! # Characterizing safe requests by a vertex-deleted search -/
namespace Poly.Layout.Mandate
open Trim Gap Gap.Contraction Gap.Links GraphicTSP GraphicTSP.PolyTime Finset
open Turing.MultiTapeTM ComputableInPolyTime Gap.Missing Gap.Labelled Gap.Circle.Stem
open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E] {a b : E → Fin n}
    {G : MGraph} {v i j : Fin n} {e f : E} {U : Finset E} {s : List ℕ} {r : Rows}


namespace Tape
variable (D : Tape a b G)
include D

omit [Fintype E] [DecidableEq E] in
theorem outside_iff (hi : i ≠ v) :
    outside G v.val i.val j.val ↔ Outside a b v i j := by
  let S := avoid G.verts v.val
  let R := component (adjacency G) S i.val
  have h (u : Fin n) : u ∈ decode Fin.val S ↔ u ≠ v :=
    in_decode.trans (D.reads.avoiding u v)
  rw [outside,List.contains_iff_mem]
  constructor
  · intro hm T ht
    exact D.reads.propagate (s:=S) List.filter_sublist.subset (fun x => i ∈ T ↔ x ∈ T) Iff.rfl
      (by
        rintro u hu w hw ⟨_,e,hj⟩ hh
        change (a e = u ∧ b e = w) ∨ (a e = w ∧ b e = u) at hj
        rcases hj with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact hh.trans (ht e ((h _).mp hu) ((h _).mp hw))
        exact hh.trans (ht e ((h _).mp hw) ((h _).mp hu)).symm) hm
  intro ho
  have step (u w : Fin n) (hu : u ≠ v) (hw : w ≠ v)
      (ha : (Separation.graph (asEnds a b)).Adj u w) :
      u ∈ decode Fin.val R ↔ w ∈ decode Fin.val R := by
    simp only [in_decode]
    exact ⟨D.reads.component_step (in_decode.mp ((h _).mpr hw)) ha,
      D.reads.component_step (in_decode.mp ((h _).mpr hu)) ha.symm⟩
  have hc (e) (ha : a e ≠ v) (hb : b e ≠ v) : a e ∈ decode Fin.val R ↔ b e ∈ decode Fin.val R :=
    step _ _ ha hb ⟨D.ne e,e,.inl ⟨rfl,rfl⟩⟩
  exact in_decode.mp ((ho _ hc).mp (in_decode.mpr (comp_self (in_decode.mp ((h _).mpr hi)))))

omit [Fintype E] [DecidableEq E] in
theorem at_site (he : touches G v.val (D.pos e)) :
    ∃ i : Fin n, away G v.val (D.pos e) = i.val ∧ Touch a b v e i := by
  have hh : G.endsN (D.pos e) = G.ends (D.idx e) := by
    simp [MGraph.endsN,MGraph.ends,pos,List.getD_eq_getElem?_getD]
  have h : ∃ i : Fin n, away G v.val (D.pos e) = i.val := by
    unfold away
    rcases D.ends e with h|h <;> rw [hh,h] <;> split <;> exact ⟨_,rfl⟩
  obtain ⟨i,hi⟩ := h
  exact ⟨i,hi,D.contact.mp ⟨he,hi⟩⟩

end Tape
end Poly.Layout.Mandate
