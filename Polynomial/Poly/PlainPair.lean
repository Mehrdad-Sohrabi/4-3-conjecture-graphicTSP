import Poly.PlainDelete

namespace Poly.Plain
open Poly.Trim Poly.Layout GraphicTSP GraphicTSP.Input Gap Gap.Circle Gap.Contraction Gap.Ear Finset
open scoped Classical
variable {n : ℕ} {M G : SimpleGraph (Fin n)} {k : Member M}
    {s : List ℕ} {a b : Fin (fiber k).card} {x : ℕ}
    (W : Wheel G k)

theorem close_ok (hv : Trim.Valid n s) (hs : elems n s = fiber k)
    (hn : a ≠ b) (hc : Close a b) :
    ¬ balanced (hostRows (graphInput G)) s (W.point a).val (W.point b).val := by
  intro hbal
  have he := (test_iff W hv hs a b).mp hbal
  obtain ⟨x,hx,hr⟩ := he
  have h₁ := size a b
  have h₂ := size b a
  have h₃ := total hn
  unfold Close at hc
  rcases hue W hv hs hn hx with he|he|he
  · rw [he] at hr; unfold Middle at hr; omega
  · rw [he] at hr; unfold Middle at hr; omega
  exact he hr

theorem usable (hv : Trim.Valid n s) (hs : elems n s = fiber k) (hn : a ≠ b)
    (ht : ¬ balanced (hostRows (graphInput G)) s (W.point a).val (W.point b).val) :
    Close a b ∨ W.chord a b := by
  by_contra! bad
  obtain ⟨hc,hw⟩ := bad
  obtain ⟨i,hi,hn'⟩ := Ear.interior W.large hc
  have hi' : i ∈ segment a b := mem_erase.mpr ⟨hn',hi⟩
  let t := inner s (W.point a).val (W.point b).val
  let P := white W t (W.point i).val
  have hmono : ∀ j ∈ segment a b, j ∈ P ↔ finRotate _ a ∈ P := by
    apply monochrome hn
    intro j hj hk
    rw [white_mem,white_mem]
    exact ⟨(readHost G).component_step ((inner_iff W hs _).mpr (inside_ne hk)) (W.cycle j),
      (readHost G).component_step ((inner_iff W hs _).mpr (inside_ne hj)) (W.cycle j).symm⟩
  have hx : (W.point i).val ∈ t := (inner_iff W hs i).mpr (inside_ne hi')
  have heq : P = segment a b := by
    apply Subset.antisymm (black W hv hs hn hw hi')
    exact fun j hj => (hmono j hj).mpr ((hmono i hi').mp ((white_mem W _).mpr (comp_self hx)))
  apply ht
  apply (test_iff W hv hs _ _).mpr
  refine ⟨_,hx,?_⟩
  change Middle _ P.card
  rw [heq]
  have h₁ := size a b
  have h₂ := size b a
  have h₃ := total hn
  unfold Close at hc
  unfold Middle
  omega

end Poly.Plain
