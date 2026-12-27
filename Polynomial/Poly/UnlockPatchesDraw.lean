import Poly.UnlockPatches
import Poly.WeaveMeans

/-! # Both states of each physical patch are available in the computed pool -/
namespace Poly.Unlock.Patches
open GraphicTSP Poly.Trim Poly.Block Poly.Unlock.Seam
open Finset Gap Gap.Blocks Gap.Replacement
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {S T : Finset V}
    {n : ℕ} {f : Fin n ≃ V} {A : Rows} {u v : ↥S} {a b : ↥T}

variable {L : List ℕ} {B : Trim.Pair}

def select (B : Trim.Pair) (p : Bool) := if p then B.2 else B.1

structure Ticket (f : Fin n ≃ V) (G : SimpleGraph V) (A : Rows) (S : Finset V)
    (u v : ↥S) (L : List ℕ) (B : Trim.Pair) : Prop where
  numbering : Located f S L
  valid : Table numbering.chart (part G S) u v B
  listed : ∀ p, (L,select B p) ∈ sheets A

theorem draw (h : Detached.Realized f G S (Detached.list A)) :
    ∃ (u v : ↥S) (a b : V), u ≠ v ∧ a ∉ S ∧ b ∉ S ∧ G.Adj a u.val ∧ G.Adj b v.val ∧
      ∃ L B, Ticket f G A S u v L B := by
  obtain ⟨u,v,a,b,hu,ha,hb,hx,hy,w,hw,_,i,hi⟩ := h
  refine ⟨u,v,a,b,hu,ha,hb,hx,hy,_,_,i,hi,fun p => ?_⟩
  exact List.mem_flatMap.mpr ⟨w,hw,by cases p <;> simp [picks,select]⟩

namespace Ticket

variable (t : Ticket f G A S u v L B)
include t

noncomputable def state (p : Bool) := back t.numbering.chart (select B p)

lemma physical (p : Bool) : Physical (part G S) (t.state p) := by
  obtain ⟨hc,ho,_⟩ := t.valid
  cases p
  · exact ⟨hc.symm,hc.supp,hc.conn⟩
  exact ⟨ho.symm,ho.supp,ho.conn⟩

lemma odd (p : Bool) (i : ↥S) : Odd (deg (t.state p) i) ↔ p = true ∧ (i = u ∨ i = v) := by
  cases p
  · simp only [Bool.false_eq_true,false_and,iff_false]
    exact Nat.not_odd_iff_even.mpr (t.valid.1.even i)
  simp only [true_and]
  exact t.valid.2.1.odd i

lemma price {I : Type} [Fintype I] {w : I → ℝ}
    (hw : ∑ i, w i = 1) (p : I → Bool)
    (ht : (∑ i, if p i then w i else 0) = 2 / 3) :
    ∑ i, w i * (3 * Gap.length (t.state (p i))) ≤ 4 * (S.card:ℝ) - 6 := by
  have hf : (∑ i, if p i = false then w i else 0) = 1 / 3 := by
    have ha : (∑ i, if p i = false then w i else 0) +
        (∑ i, if p i then w i else 0) = 1 := by
      rw [← sum_add_distrib,← hw]
      exact sum_congr rfl (by intro i _;cases p i <;> simp)
    linarith
  rw [Weave.states_mean p w (fun a => 3 * Gap.length (t.state a)),Fintype.sum_bool,hf,ht]
  have he := t.valid.2.2
  rw [Fintype.card_coe] at he
  simp [state,select]
  linarith

end Ticket

end Poly.Unlock.Patches
