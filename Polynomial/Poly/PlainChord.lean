import Poly.PlainPair

namespace Poly.Plain
open Poly.Trim Poly.Layout GraphicTSP GraphicTSP.Input Gap Gap.Circle Gap.Contraction Gap.Ear Finset
open scoped Classical
variable {n : ℕ} {M G : SimpleGraph (Fin n)} {k : Member M}
    {s : List ℕ} {a b : Fin (fiber k).card} {x : ℕ}
    (W : Wheel G k)

theorem chord_ok (hv : Trim.Valid n s) (hs : elems n s = fiber k)
    (hn : a ≠ b) (hc : W.chord a b) :
    ¬ balanced (hostRows (graphInput G)) s (W.point a).val (W.point b).val := by
  obtain ⟨i,hi,hna,j,hj,hnb,he⟩ := hc
  have hi' : i ∈ segment a b := mem_erase.mpr ⟨hna,hi⟩
  have hj' : j ∈ segment b a := mem_erase.mpr ⟨hnb,hj⟩
  intro hbal
  obtain ⟨x,hx,hr⟩ := (test_iff W hv hs a b).mp hbal
  let t := inner s (W.point a).val (W.point b).val
  have eq : i ∈ white W t x ↔ j ∈ white W t x := by
    rw [white_mem,white_mem]
    exact ⟨(readHost G).component_step ((inner_iff W hs _).mpr
      (inside_ne hj').symm) he,
      (readHost G).component_step ((inner_iff W hs _).mpr (inside_ne hi')) he.symm⟩
  rcases hue W hv hs hn hx with h|h|h
  · rw [h] at eq
    exact disjoint_left.mp (apart hn) (eq.mp hi') hj'
  · rw [h] at eq
    exact disjoint_left.mp (apart hn) hi' (eq.mpr hj')
  exact h hr

end Poly.Plain
