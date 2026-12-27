import Poly.PlainWheel

namespace Poly.Plain
open Poly.Trim Poly.Layout GraphicTSP GraphicTSP.Input Gap Gap.Circle Gap.Contraction Gap.Ear Finset
open scoped Classical
variable {n : ℕ} {M G : SimpleGraph (Fin n)} {k : Member M}
    {s : List ℕ} {a b : Fin (fiber k).card} {x : ℕ}
    (W : Wheel G k)

theorem decode_inner (hv : Trim.Valid n s) (hs : elems n s = fiber k)
    (hx : x ∈ inner s (W.point a).val (W.point b).val) :
    ∃ i, (W.point i).val = x ∧ i ≠ a ∧ i ≠ b := by
  have h := (List.mem_filter.mp hx).1
  let v : Fin n := ⟨x,hv.2 _ h⟩
  have hm : v ∈ fiber k := hs ▸ mem_elems.mpr h
  have he : (W.point (W.pos v)).val = x := congrArg Fin.val (W.point_pos (mem_fiber.mp hm))
  exact ⟨_,he,(inner_iff W hs _).mp (by rw [he];exact hx)⟩

theorem hue (hv : Trim.Valid n s) (hs : elems n s = fiber k) (hn : a ≠ b)
    (hx : x ∈ inner s (W.point a).val (W.point b).val) :
    let t := inner s (W.point a).val (W.point b).val
    let P := white W t x
    P = segment a b ∨ P = segment b a ∨ ¬ Middle (fiber k).card P.card := by
  intro t P
  obtain ⟨i,rfl,hi⟩ := decode_inner W hv hs hx
  apply split_size hn W.large
  · exact ⟨i,(white_mem W i).mpr (comp_self hx)⟩
  · intro j hj
    exact (inner_iff W hs _).mp (component_sub ((white_mem W j).mp hj))
  intro j hja hjb hya hyb
  rw [white_mem,white_mem]
  exact ⟨(readHost G).component_step ((inner_iff W hs _).mpr ⟨hya,hyb⟩) (W.cycle j),
    (readHost G).component_step ((inner_iff W hs _).mpr ⟨hja,hjb⟩) (W.cycle j).symm⟩

theorem black (hv : Trim.Valid n s) (hs : elems n s = fiber k)
    (hn : a ≠ b) (hc : ¬ W.chord a b)
    {i : Fin (fiber k).card} (hi : i ∈ segment a b) :
    let t := inner s (W.point a).val (W.point b).val
    white W t (W.point i).val ⊆ segment a b := by
  intro t j hj
  let f (v : Fin n) := ∃ i ∈ segment a b, W.point i = v
  have hs' : t ⊆ List.range n :=
    fun _ ht => List.mem_range.mpr (hv.2 _ (List.mem_filter.mp ht).1)
  have hm : f (W.point j) := by
    apply (readHost G).propagate hs' f (x:=W.point i) ⟨i,hi,rfl⟩ _ ((white_mem W _).mp hj)
    rintro u _ v hv' ha ⟨r,hr,rfl⟩
    obtain ⟨k,hk,hx⟩ := decode_inner W hv hs (in_decode.mp hv')
    have he : W.point k = v := Fin.ext hk
    rcases (together hn).mpr hx with hk|hk
    · exact ⟨k,hk,he⟩
    obtain ⟨hne,h₁⟩ := mem_erase.mp hr
    obtain ⟨hne',h₂⟩ := mem_erase.mp hk
    exact (hc ⟨r,h₁,hne,k,h₂,hne',by rw [he];exact ha⟩).elim
  obtain ⟨r,hr,he⟩ := hm
  exact W.atPos.injective (Subtype.ext he) ▸ hr

theorem test_iff (hv : Trim.Valid n s) (hs : elems n s = fiber k) (a b : Fin (fiber k).card) :
    let t := inner s (W.point a).val (W.point b).val
    balanced (hostRows (graphInput G)) s (W.point a).val (W.point b).val ↔
      ∃ x ∈ t, Middle (fiber k).card (white W t x).card := by
  intro t
  have hsub : elems n t ⊆ fiber k := fun _ hu =>
    hs ▸ mem_elems.mpr (List.mem_filter.mp (mem_elems.mp hu)).1
  have ht : Trim.Valid n t := hv.sub List.filter_sublist
  have hl := hv.card
  rw [hs] at hl
  simp only [balanced,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,Middle,white_size W ht hsub,hl,t]

end Poly.Plain
