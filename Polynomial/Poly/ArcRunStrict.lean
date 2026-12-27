import Poly.ArcRunMount
import Poly.ArcRunValue
import Poly.WheelTransport
/-! # Strict open rows for a short arc or a crossing chord -/
namespace Poly.ArcRun
open Poly.Trim Gap Gap.Circle Gap.Ear Gap.Contraction Finset
open scoped Classical
variable {n t : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {k : C.Piece}
  {A : Rows} {p a : Fin (fiber k).card}

theorem menu_short (e : Fin t ≃ ↥(fiber k)) (hA : Codes A ((inside k).comap e))
    (ord : C.Ordinary k) (W : Wheel G k) (hw : Follows (C:=C) W)
    (ha : p ≠ a) (hs : 2 * (arc p a).card + 2 ≤ (fiber k).card) :
    Offered (C:=C) A e (W.atPos p) (W.atPos a) := by
  let : NeZero (fiber k).card := ⟨by have := W.large;omega⟩
  have hq : 3 ≤ (fiber k).card := le_trans (by decide) W.large
  let f := (Equiv.addLeft p).trans W.atPos
  have h₀ : 0 < a-p := by
    have hn : a-p ≠ 0 := sub_ne_zero.mpr ha.symm
    have h0 := Fin.val_zero (fiber k).card
    omega
  obtain ⟨hf,hg⟩ := shifted W hw p
  let M := physical (gate 0 (a-p) true)
  obtain ⟨x,hx⟩ := arc_entries h₀
  obtain ⟨B,hB,he⟩ := build hq e hA (Layout.Mandate.ordinary_degree ord)
    f hf x (a-p) 0 0 M hx
  refine ⟨B,hB,?_⟩
  rw [he]
  have hd : Draw ((Wheel.localGraph G k).comap f) M :=
    ⟨Labelled.matrix_symm _ _ _,Circle.support hg _,gate_connected _ _ _⟩
  have ho : OpenTour (Wheel.localGraph G k) (f 0) (f (a-p)) (relabel f M) := by
    apply lift_open f M hd
    intro i
    rw [Nat.odd_iff,gate_parity h₀.ne]
    simp; tauto
  have hh (x) : f x = W.atPos (p + x) := rfl
  rw [hh,hh,add_zero,add_comm p,sub_add_cancel] at ho
  refine ⟨ho,?_⟩
  rw [relabel_length]
  unfold M
  rw [gate_cost,offset_card ha]
  have hc : 2 * ((arc p a).card : ℝ) + 2 ≤ ((fiber k).card : ℝ) := by exact_mod_cast hs
  norm_num
  linarith

theorem menu_chord (e : Fin t ≃ ↥(fiber k)) (hA : Codes A ((inside k).comap e))
    (ord : C.Ordinary k) (W : Wheel G k) (hw : Follows (C:=C) W)
    (ha : p ≠ a) (hc : W.chord p a) :
    Offered (C:=C) A e (W.atPos p) (W.atPos a) := by
  have hq : 3 ≤ (fiber k).card := le_trans (by decide) W.large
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
  let f := (Equiv.addLeft p).trans W.atPos
  have apply (x) : f x = W.atPos (p + x) := rfl
  have back (x) : f (x - p) = W.atPos x := by rw [apply,add_comm,sub_add_cancel]
  have hcycle (u) : ((Wheel.localGraph G k).comap f).Adj u (finRotate _ u) := by
    change G.Adj (f u).val (f _).val
    rw [apply,apply,← rotate_add]
    exact W.cycle _
  have hxy : ((Wheel.localGraph G k).comap f).Adj (i - p) (j - p) := by
    change G.Adj (f _).val (f _).val
    rw [back,back]
    exact hij
  obtain ⟨h₁,h₂,h₃,h₄⟩ := chordGate_spec hx hxk hky true hcycle hxy
  let m := chordGate (i - p) (a - p) (j - p) true
  have hdraw : Draw ((Wheel.localGraph G k).comap f) m := ⟨h₁,h₂,h₃⟩
  have odd (x) : Odd (deg m x) ↔ x = 0 ∨ x = a - p := by
    rw [Nat.odd_iff,show deg m x % 2 = _ from h₄ x]
    simp
    tauto
  have h := lift_open f m hdraw odd
  rw [back,apply,add_zero] at h

  have hf := (shifted W hw p).1
  let r := cheaper (i-p) (a-p) (j-p)
  have hr : bit r < (fiber k).card := by unfold bit;split <;> omega
  obtain ⟨B,hB,he⟩ := build hq e hA (Layout.Mandate.ordinary_degree ord)
    f hf (i-p) (a-p) (j-p) ⟨bit r,hr⟩ m (chord_entries hx ((hx.trans hxk).trans hky) r)
  refine ⟨B,hB,?_⟩
  rw [he]
  refine ⟨h,?_⟩
  rw [relabel_length]
  exact le_sub_iff_add_le.mp (chord_short hx hxk hky)

theorem menu_packed (e : Fin t ≃ ↥(fiber k)) (hA : Codes A ((inside k).comap e))
    (ord : C.Ordinary k) (W : Wheel G k) (hw : Follows (C:=C) W)
    (ha : p ≠ a) (hc : Circle.Close p a ∨ W.chord p a) :
    Offered (C:=C) A e (W.atPos p) (W.atPos a) := by
  rcases hc with (hs|hs)|hs
  · exact menu_short e hA ord W hw ha hs
  · exact (menu_short e hA ord W hw ha.symm hs).swap
  exact menu_chord e hA ord W hw ha hs

theorem menu_open (e : Fin t ≃ ↥(fiber k)) (hA : Codes A ((inside k).comap e))
    (ord : C.Ordinary k) (W : Wheel G k)
    (ha : p ≠ a) (hc : Circle.Close p a ∨ W.chord p a) :
    ∃ B ∈ menu A, OpenTour (Wheel.localGraph G k) (W.atPos p) (W.atPos a) (Unlock.back e B) ∧
      2 * Gap.length (Unlock.back e B) + 6 ≤ 3 * ((fiber k).card : ℝ) := by
  obtain ⟨W',hw⟩ := packed_wheel ord
  obtain ⟨p',a',hp,ha',hc'⟩ := WheelTransport.transport W' ha hc
  have hne : p' ≠ a' := by
    intro h
    exact ha (W.atPos.injective (hp.symm.trans ((congrArg W'.atPos h).trans ha')))
  rw [← hp,← ha']
  exact menu_packed e hA ord W' hw hne hc'

end Poly.ArcRun
