import Poly.UnlockTime
import Poly.UnlockOne
import Poly.UnlockTransfer
import Poly.SiteSelection

/-! # From unadorned adjacency lists to the strict two-terminal table
The input carries only the graph and the terminal numbers. A ring
cover, protected triple, list of shores or exceptional arm need not be
provided to the algorithm. -/
namespace Poly.Unlock
open GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM
open Finset Gap Gap.Adaptive Gap.Source Gap.Slots Gap.Shore Poly.Block Poly.Trim
open scoped Classical
variable {n : ℕ} {V : Type} [Fintype V] [DecidableEq V] {A : Rows}
    {G F : SimpleGraph V} {p a : V} {C : Finset V} (e : Fin n ≃ V)

theorem strict_machine :
    RunsInPolyTime ERoute EP solve ∧
      ∀ {n : ℕ} {V : Type} [Fintype V] [DecidableEq V]
        (e : Fin n ≃ V) {G F : SimpleGraph V} {p a : V} {C : Finset V} {A : Rows},
        Codes A (G.comap e) → Gap.Adaptive.Marked G p a C F →
          Table e G p a (solve (A,(e.symm p).val,(e.symm a).val)) :=
  ⟨runsInPolyTime_of_computableInPolyTime solve_time,by
    intro n V _ _ e G F p a C A ha h
    exact table_names e (marked ha (mark_names e h))⟩

theorem kernel_table (ha : Codes A (G.comap e)) (h : KernelPiece G p a) :
    Table e G p a (trial (A,(e.symm p).val,(e.symm a).val)) :=
  table_names e (piece_spec ha (piece_names e h.toPiece) (noncycle_names e h.noncycle))

theorem Table.strict {z : Trim.Pair} (ht : Table e G p a z) : Strict G p a :=
  ⟨_,_,ht.1,ht.2.1,by linarith [ht.2.2]⟩

noncomputable def input (G : SimpleGraph V) : Rows :=
  (List.ofFn (fun i : Fin n => (List.finRange n).filter (fun j => G.Adj (e i) (e j))))
    |>.map (List.map Fin.val)

omit [Fintype V] [DecidableEq V] in
theorem input_codes (G : SimpleGraph V) : Codes (input e G) (G.comap e) := by
  refine ⟨by simp [input],?_⟩
  intro i j
  simp [input,row,List.getD_eq_getElem?_getD,Fin.val_inj]

open Blocks

theorem continuation (p a c : V) (C : Finset V) (eff : V → Prop) :
    Continue G p a c C eff := by
  intro x r Y _ b _ hk
  let e := (Fintype.equivFin ↥(insert r Y)).symm
  exact Table.strict e (kernel_table e (input_codes e _) hk)

open Gap.Contraction Gap.Ear.Wiring
variable {D : Cover G} {k : D.Piece} {s t : ↥(fiber k)}

theorem member_machine :
    RunsInPolyTime ERoute EP solve ∧
    ∀ {n : ℕ} (f : Fin n ≃ ↥(fiber k)) {A : Rows}, Codes A ((inside k).comap f) →
      D.RingMember k → ¬ D.Exceptional k → s ≠ t →
      (∀ i : ↥(fiber k), D.Corner i.val → i ≠ s → i ≠ t → (neigh (inside k) i).card = 3) →
      (∀ S : Finset ↥(fiber k), s ∉ S → t ∉ S →
        ∀ i ∈ S, (neigh (inside k) i).card = 3 → d (inside k) S ≠ 2) →
      Table f (inside k) s t (solve (A,(f.symm s).val,(f.symm t).val)) := by
  refine ⟨strict_machine.1,?_⟩
  intro n f A hA hk hn hpa hcorn haway
  apply strict_machine.2 f hA (Member.marked hk hn hpa _ hcorn haway)
  obtain ⟨i,hi,hc⟩ := hk
  let w : ↥(fiber k) := ⟨i,mem_fiber.mpr hi⟩
  obtain ⟨u,hu,v,hv,huv⟩ := one_lt_card.mp (show 1 < (neigh (Member.red D k) w).card by
    rw [Member.degree w hc];decide)
  have one (j : ↥(fiber k)) (hj : D.Corner j.val)
      (hh : ∀ i, (neigh (inside k) i).card ≠ 3) : j = s ∨ j = t := by
    by_contra! hn'
    exact hh j (hcorn j hj hn'.1 hn'.2)
  by_contra! hh
  have eu := mem_neigh.mp hu
  have ev := mem_neigh.mp hv
  have hw := one w hc hh
  have hu' := one u ⟨w.val,mem_neigh.mpr (show D.F.Adj u.val w.val from eu.symm)⟩ hh
  have hv' := one v ⟨w.val,mem_neigh.mpr (show D.F.Adj v.val w.val from ev.symm)⟩ hh
  have := eu.ne
  have := ev.ne
  grind

end Poly.Unlock
