import Poly.SuppressBody
import Poly.SuppressTerminal
/-! # Cubic kernel recovery from subcubic bridgeless inputs -/
namespace Poly.Suppress
open GraphicTSP Cut Finset

variable {G : MGraph} {T : Ids}

theorem finished (hw : G.WF) (T : Ids) : candidates (core G T) T = [] := by
  have hs (n : ℕ) : candidates (run G T n).1 T = [] ∨
      (run G T n).1.card + n ≤ G.card := by
    induction n with
    | zero => exact Or.inr le_rfl
    | succ n ih =>
      have he : run G T (n+1) = next T (run G T n) := Function.iterate_succ_apply' _ _ _
      rw [he]
      by_cases h : candidates (run G T n).1 T = []
      · exact Or.inl (by simpa [next,h] using h)
      have ht := (picked h).card (run_trace hw T n).wf
      right
      simp only [next,List.isEmpty_iff,h,ite_false]
      have := ih.resolve_left h
      omega
  rcases hs G.card with h|h
  · exact h
  have ht : (core G T).verts.length = 0 := by
    change (run G T G.card).1.verts.length = 0
    unfold MGraph.card at *
    omega
  simp [candidates,List.length_eq_zero_iff.mp ht]

theorem preserve {P : MGraph → Prop} (h : P G) (T : Ids)
    (f : ∀ H v, P H → Smooth H T v → P (erase H v)) : P (core G T) := by
  suffices hu : ∀ n, P (run G T n).1 from hu _
  intro n
  induction n with
  | zero => exact h
  | succ n ih =>
    have he : run G T (n+1) = next T (run G T n) := Function.iterate_succ_apply' _ _ _
    rw [he]
    by_cases hn : candidates (run G T n).1 T = []
    · simpa [next,hn] using ih
    simp only [next,List.isEmpty_iff,hn,ite_false]
    exact f _ _ ih (picked hn)

theorem cubic_core (hw : G.WF) (hb : G.IsBridgeless) (hd : ∀ v ∈ G.verts, G.deg v ≤ 3)
    (hex : ∃ v ∈ G.verts, G.deg v = 3) : Cut.Kernel (core G []) := by
  obtain ⟨i,hi,hc⟩ := hex
  have hn : 2 ≤ G.card := by
    have hp : 0 < (delta G {i}).card := by rw [delta_singleton hw,hc]; decide
    obtain ⟨e,_⟩ := card_pos.mp hp
    exact order_of_two hw (hw.fst_mem e) (hw.snd_mem e) (hw.fst_ne_snd e)
  let P (H : MGraph) := Body H ∧ i ∈ H.verts ∧ H.deg i = 3
  have hx : P G := ⟨⟨hw,from_bridgeless hb,hd,hn⟩,hi,hc⟩
  have ht : P (core G []) := by
    apply preserve (P:=P) hx
    rintro H v ⟨h,hi,hj⟩ s
    have hne : i ≠ v := by
      have := s.removed h.wf
      intro he;rw [he] at hj;omega
    have hr := s.mem_erase.mpr ⟨hi,hne⟩
    exact ⟨h.step s,hr,(s.retain_degree h.wf hr).trans hj⟩
  obtain ⟨h,hi',hc'⟩ := ht
  refine ⟨h.wf,?_,h.strong,h.order⟩
  intro v hv
  by_contra ha
  have hh : (core G []).deg v = 2 := by
    have := h.low hv
    have := h.high v hv
    omega
  have hs : Smooth (core G []) [] v := h.smooth hv hh (by simp) (h.many_of_mixed hv hh hi' hc')
  exact List.ne_nil_of_mem (can.mpr hs) (finished hw [])

end Poly.Suppress
