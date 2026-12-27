import Poly.RemoteRunLaw

/-! # Reading the parity of a two-wire gate by index

On a pair one tests for both a selected and an unselected index. This
test needs no assumption that the input list is duplicate-free. -/
namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical

open Poly.Kernel

def gateBit (Q : Rows) (v : ℕ) (x : List Bool) :=
  (row Q v).any (fun i => x.getD i false) &&
    (row Q v).any (fun i => !(x.getD i false))

@[fun_prop] theorem gateBit_time {α : Type} {e : α ↪ List Bool}
    {Q : α → Rows} {v : α → ℕ} {x : α → List Bool}
    (hq : ComputableInPolyTime Q e ER) (hv : ComputableInPolyTime v e encUnary)
    (hx : ComputableInPolyTime x e Program.EB) :
    ComputableInPolyTime (fun z => gateBit (Q z) (v z) (x z)) e encBool := by
  unfold gateBit
  fun_prop

theorem pair_flag {E : Type} [DecidableEq E] {U : Finset E} {B : E → Bool} (ht : U.card = 2) :
    flag U B = true ↔
      (∃ e ∈ U, B e = true) ∧ (∃ e ∈ U, B e = false) := by
  obtain ⟨a,b,hne,rfl⟩ := card_eq_two.mp ht
  rw [flag,card_filter,sum_insert (by simpa using hne : a ∉ ({b} : Finset E)),sum_singleton]
  simp only [exists_mem_insert,mem_singleton,exists_eq_left]
  cases B a <;> cases B b <;> decide

theorem read_pair {E : Type} [DecidableEq E] {a b : E → Fin n} {H : MGraph}
    {D : Outer.Encoding a b H} {Q : Rows} {P : Fin n → Finset E} {v : Fin n}
    (hq : Outer.Requests D Q P) (ht : (P v).card = 2)
    (p : Coupling.Law (List Bool)) (i : Idx p) :
    gateBit Q (D.name v) (p.cells.get i).value = flag (P v) (D.row p i) := by
  rw [Bool.eq_iff_iff,pair_flag ht]
  simp only [gateBit,row,Bool.and_eq_true,List.any_eq_true,Bool.not_eq_true',hq.mem]
  constructor
  · rintro ⟨⟨_,⟨a,ha,rfl⟩,hb⟩,⟨_,⟨b,hb',rfl⟩,ha'⟩⟩
    exact ⟨⟨a,ha,hb⟩,⟨b,hb',ha'⟩⟩
  rintro ⟨⟨a,ha,hb⟩,⟨b,hb',ha'⟩⟩
  exact ⟨⟨_,⟨a,ha,rfl⟩,hb⟩,⟨_,⟨b,hb',rfl⟩,ha'⟩⟩

end Poly.Layout.Physical.Remote
