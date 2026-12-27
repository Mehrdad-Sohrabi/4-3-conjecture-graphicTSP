import Poly.SheetCheckEdges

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

theorem positions (h : Recorded d C) (hw : Written d C X w) (j : ℕ) :
    j ∈ Outer.indices (graph (graphInput G,d) w.1) ↔ ∃ e, ((encoding h hw).idx e).val = j :=
  (tape h hw).positions _

theorem edges_iff (h : Recorded d C) (hw : Written d C X w)
    (hz : ∀ v : Fin n, v.val ∈ u.1.1 ↔ v ∈ Z) :
    edges (graph (graphInput G,d) w.1) (row (fibers d) (name d C k)) D u = true ↔
      ∃ i j : X.Wire, u.1.2.1 = ((encoding h hw).idx i).val ∧ u.1.2.2 = ((encoding h hw).idx j).val ∧
        i ≠ j ∧ Accounts.crosses X.a X.b (fiber k) Z = {i,j} ∧
        ∀ e, X.a e ∈ Z ∨ X.b e ∈ Z → ((encoding h hw).idx e).val ∉ D := by
  have htest (a b : Bool) : (a == b) = true ↔ (a = true ↔ b = true) := by
    cases a <;> cases b <;> decide
  simp only [edges,Bool.and_eq_true,List.contains_iff_mem,positions h hw,bne_iff_ne,List.all_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨i,hi⟩,⟨j,hj⟩⟩,hn⟩,ht⟩
    refine ⟨i,j,hi.symm,hj.symm,fun he => hn (by rw [←hi,←hj,he]),?_,?_⟩
    · ext e
      have hh := (ht _ ⟨e,rfl⟩).1
      rw [htest,Bool.or_eq_true,beq_iff_eq,beq_iff_eq,←hi,←hj,Fin.val_inj,Fin.val_inj,
        (encoding h hw).idx.injective.eq_iff,(encoding h hw).idx.injective.eq_iff,
        crossing_iff h hw hz] at hh
      rw [mem_insert,mem_singleton]
      exact hh.symm
    intro e
    exact (clear_iff h hw hz e).mp (ht _ ⟨e,rfl⟩).2
  rintro ⟨i,j,hi,hj,hn,hc,ht⟩
  refine ⟨⟨⟨⟨i,hi.symm⟩,⟨j,hj.symm⟩⟩,?_⟩,?_⟩
  · rw [hi,hj]
    exact Fin.val_injective.ne ((encoding h hw).idx.injective.ne hn)
  rintro _ ⟨e,rfl⟩
  refine ⟨?_,(clear_iff h hw hz e).mpr (ht e)⟩
  rw [htest,Bool.or_eq_true,beq_iff_eq,beq_iff_eq,hi,hj,Fin.val_inj,Fin.val_inj,
    (encoding h hw).idx.injective.eq_iff,(encoding h hw).idx.injective.eq_iff,
    crossing_iff h hw hz,hc,mem_insert,mem_singleton]

end Check
end Poly.Layout.Physical.Remote
