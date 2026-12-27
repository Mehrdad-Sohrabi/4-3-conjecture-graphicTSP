import Gap.EarStates
import Mathlib.Algebra.Group.Fin.Basic

/-! # Reindexing a physical chord at the first port -/
noncomputable section
namespace Gap.Ear
open Circle Finset Contraction
open scoped Classical

lemma offset_val {n : ℕ} (i p : Fin n) :
    (i-p).val = if p.val ≤ i.val then i.val - p.val else n - p.val + i.val := by
  split
  · exact Fin.sub_val_of_le (by omega)
  rw [Fin.val_sub,Nat.mod_eq_of_lt (by omega)]

lemma offset_lt {n : ℕ} {p a : Fin n} (hne : p ≠ a) (i : Fin n) :
    i ∈ arc p a ↔ i - p < a - p := by
  unfold arc
  split <;> simp only [mem_compl,mem_Ico,Fin.lt_def,Fin.le_def,offset_val] <;>
    split_ifs <;> omega

lemma rotate_add {n : ℕ} [NeZero n] (p i : Fin n) :
    finRotate n (p + i) = p + finRotate n i := by
  apply Fin.ext
  simp only [Circle.step_val,Fin.val_add_eq_ite]
  split_ifs <;> omega

namespace Wheel
variable {V : Type} [Fintype V] [DecidableEq V] {M G : SimpleGraph V} {k : Member M}
  (W : Wheel G k) {p a : Fin (fiber k).card}

lemma chord_state (ha : p ≠ a) (hc : W.chord p a) : W.Affordable p a 6 := by
  let : NeZero (fiber k).card := ⟨by have := W.large;omega⟩
  obtain ⟨i,hi,hp,j,hj,hja,hij⟩ := hc
  have hx : 0 < i - p := by
    have hn : i - p ≠ 0 := sub_ne_zero.mpr hp
    have h0 : (0 : Fin (fiber k).card).val = 0 := Fin.val_zero _
    omega
  have hxk := (offset_lt ha _).mp hi
  have hky : a - p < j - p := by
    have hh := (arc_reverse ha _).mp hj
    rw [offset_lt ha] at hh
    exact lt_of_le_of_ne (le_of_not_gt hh) (fun h => hja (sub_left_inj.mp h.symm))
  let e := (Equiv.addLeft p).trans W.atPos
  have apply (x) : e x = W.atPos (p + x) := rfl
  have back (x) : e (x - p) = W.atPos x := by rw [apply,add_comm,sub_add_cancel]
  have hcycle (u) : ((localGraph G k).comap e).Adj u (finRotate _ u) := by
    change G.Adj (e u).val (e _).val
    rw [apply,apply,← rotate_add]
    exact W.cycle _
  have hxy : ((localGraph G k).comap e).Adj (i - p) (j - p) := by
    change G.Adj (e _).val (e _).val
    rw [back,back]
    exact hij
  obtain ⟨h₁,h₂,h₃,h₄⟩ := chordGate_spec hx hxk hky true hcycle hxy
  let m := chordGate (i - p) (a - p) (j - p) true
  have hdraw : Draw ((localGraph G k).comap e) m := ⟨h₁,h₂,h₃⟩
  have odd (x) : Odd (deg m x) ↔ x = 0 ∨ x = a - p := by
    rw [Nat.odd_iff,show deg m x % 2 = _ from h₄ x]
    simp
    tauto
  have h := lift_open e m hdraw odd
  rw [back,apply,add_zero] at h
  refine ⟨_,h,?_⟩
  rw [relabel_length]
  have hh : 2 * length m ≤ 3 * ((fiber k).card : ℝ) - 6 := chord_short hx hxk hky
  linarith

end Wheel
end Gap.Ear
