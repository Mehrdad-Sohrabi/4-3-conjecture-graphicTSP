import Gap.AdaptiveConnectivity

/-! # Primitive completed kernels of arbitrary subdivision lengths -/
noncomputable section
namespace Gap.Adaptive
open Finset GraphicTSP GraphicTSP.Matching Obstruction Peripheral
open scoped Classical
variable {J : MGraph} {U : Finset ℕ} {v : ℕ} {b : J.Edge}

def ThreeShore (J : MGraph) (U : Finset ℕ) : Prop :=
  U ⊆ J.verts.toFinset ∧ 2 ≤ U.card ∧ 2 ≤ (J.verts.toFinset \ U).card ∧
    (boundary J U).card = 3

lemma boundary_complement (h : J.WF) (U : Finset ℕ) :
    boundary J (J.verts.toFinset \ U) = boundary J U := by
  ext f
  simp only [Cubic3.cross_mem,mem_sdiff,List.mem_toFinset,h.fst_mem f,h.snd_mem f,true_and]
  tauto

lemma singleton_star (h : J.WF) (v : ℕ) : boundary J {v} = Peripheral.star J v := by
  ext f
  have := h.fst_ne_snd f
  simp only [Cubic3.cross_mem,mem_singleton,mem_star,MGraph.Incident]
  grind

lemma Cubic3.primitive (H : Cubic3 J) (hn : ∀ U, ¬ ThreeShore J U) : Primitive J := by
  refine ⟨H.wf,H.cubic,?_⟩
  intro L hL
  let U := L.toFinset
  let V := J.verts.toFinset \ U
  have su : U ⊆ J.verts.toFinset := fun i hi => List.mem_toFinset.mpr
    (hL.2.1 i (List.mem_toFinset.mp hi))
  have sv : V ⊆ J.verts.toFinset := sdiff_subset
  have eq : univ.filter (Crosses J L) = boundary J U := by
    ext f; simp [boundary,U,Crosses]
  have odd := odd_card_crosses_of_isCubic H.wf H.cubic hL
  rw [eq] at odd ⊢
  have ne (W : Finset ℕ) (hh : (boundary J W).card = (boundary J U).card) : W.Nonempty := by
    by_contra! h
    rw [h] at hh
    have hz := odd.pos
    rw [← hh] at hz
    obtain ⟨i,hi⟩ := card_pos.mp hz
    simp [boundary,Crosses] at hi
  have hu := ne U rfl
  have hv := ne V (congrArg card (boundary_complement H.wf U))
  obtain ⟨v,hv'⟩ := hv
  have le := H.cut U su hu ⟨v,List.mem_toFinset.mp (sv hv'),(mem_sdiff.mp hv').2⟩
  by_cases hh : 5 ≤ (boundary J U).card
  · exact .inl hh
  have exact3 : (boundary J U).card = 3 := by rw [Nat.odd_iff] at odd;omega
  have alt : U.card = 1 ∨ V.card = 1 := by
    have hu' := card_pos.mpr hu
    have hv'' := card_pos.mpr (show V.Nonempty from ⟨v,hv'⟩)
    by_contra! hn'
    exact hn U ⟨su,by omega,show 2 ≤ V.card by omega,exact3⟩
  have hit : ∃ i ∈ J.verts, boundary J U = Peripheral.star J i := by
    rcases alt with hu|hv
    · obtain ⟨i,hi⟩ := card_eq_one.mp hu
      exact ⟨i,List.mem_toFinset.mp (su (hi.symm ▸ mem_singleton_self _)),
        by rw [hi,singleton_star H.wf]⟩
    obtain ⟨i,hi⟩ := card_eq_one.mp hv
    exact ⟨i,List.mem_toFinset.mp (sv (hi.symm ▸ mem_singleton_self _)),
      (boundary_complement H.wf U).symm.trans
        (show boundary J V = _ by rw [hi,singleton_star H.wf])⟩
  obtain ⟨i,hi,he⟩ := hit
  right
  refine ⟨i,hi,fun f => ?_⟩
  rw [← mem_star,← he,← eq,mem_filter]
  simp

namespace Network
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {G : SimpleGraph V}
    {φ : E → J.Edge} {z c : ℕ} {s r t : V} {spoke : Fin 3 → J.Edge}

theorem two_terminal_primitive (N : Network G J (· ≠ b) φ)
    (H : Cubic3 J) (hsize : 4 ≤ J.verts.toFinset.card) (hn : ∀ U, ¬ ThreeShore J U)
    (hb : Joins b z c) (hstart : N.base s = some z) (hend : N.base t = some c) :
    ∃ a o, Tour G a ∧ OpenTour G s t o ∧
      length a + 2 * length o ≤ 4 * (Fintype.card V : ℝ) - 6 :=
  N.two_terminal (H.primitive hn) (H.simple (by omega)) H.three hb hstart hend

theorem three_terminal_primitive (N : Network G J (fun f => ¬ J.Incident f z) φ)
    (H : Cubic3 J) (hsize : 4 ≤ J.verts.toFinset.card) (hn : ∀ U, ¬ ThreeShore J U)
    (B : Spokes N s r t spoke) (hsr : s ≠ r) (hst : s ≠ t) (hrt : r ≠ t) :
    ∃ x y z, OpenTour G s r x ∧ OpenTour G s t y ∧ OpenTour G r t z ∧
      length x + length y + length z ≤ 4 * (Fintype.card V : ℝ) - 6 :=
  N.three_terminal (H.primitive hn) (H.simple (by omega)) H.three B hsr hst hrt

end Network
end Gap.Adaptive
