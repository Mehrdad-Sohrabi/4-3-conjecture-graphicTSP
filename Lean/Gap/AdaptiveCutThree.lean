import Gap.AdaptiveRemoveHub

/-! # The full strict three-terminal bound for three-edge-connected kernels -/
noncomputable section
namespace Gap.Adaptive
open Finset GraphicTSP GraphicTSP.Matching Obstruction Peripheral Flexible
open scoped Classical
variable {J : MGraph} {z c : ℕ}

namespace Cut

lemma same_target {q : ℕ} {b : J.Edge} (h : Joins b z c) (h' : Joins b z q) : c = q := by
  rcases h with h|h <;> rcases h' with h'|h' <;> grind

theorem good_spoke (h : Cubic3 J) (hs : 3 ≤ J.verts.toFinset.card)
    (hz : z ∈ J.verts) : ∃ c, ∃ f : J.Edge, Joins f z c ∧ Good J z c := by
  by_cases hn : ∃ U, ThreeShore J U
  · obtain ⟨U,m,hz'⟩ := select h.wf z hn
    obtain ⟨u,hu⟩ := card_pos.mp (show 0 < U.card by have := m.shore.2.1; omega)
    let W := rest J U
    let K := graph J W u
    have H := contract h (reverse h.wf m.shore) (away J hu)
    have zmem : z ∈ W := mem_sdiff.mpr ⟨List.mem_toFinset.mpr hz,hz'⟩
    have hzK : z ∈ K.verts := (mem_graph z).mpr (.inr zmem)
    have huK : u ∈ K.verts := (mem_graph u).mpr (.inl rfl)
    have hne : u ≠ z := ne_of_mem_of_not_mem hu hz'
    have choice : ∃ q, ∃ e : K.Edge, Joins e z q ∧
        ∃ R : Placement K z q, u = q ∨ (outgoing K R.rank u).card = 1 := by
      by_cases he : ∃ e : K.Edge, Joins e u z
      · obtain ⟨e,he⟩ := he
        obtain ⟨r,hr⟩ := num_id (fun i _ => H.three.delete H.wf i)
          (List.mem_toFinset.mpr hzK) (List.mem_toFinset.mpr huK) hne.symm
        exact ⟨u,e,Or.symm he,make H hr,Or.inl rfl⟩
      obtain ⟨q,e,he,R,hR⟩ := choose_spoke H (H.simple (size (reverse h.wf m.shore) (away J hu)))
        huK hne hzK (not_exists.mp he)
      exact ⟨q,e,he,R,Or.inr hR⟩
    obtain ⟨q,e,he,hr⟩ := choice
    have hi := (local_incident (away J hu) zmem e).mp ((incident_ends he z).mpr (.inl rfl))
    obtain ⟨c,hc⟩ := other_vertex hi
    have hrep : Joins e z (rep W u c) := by
      unfold Joins
      rw [ends]
      rcases hc with h'|h' <;> rw [h'] <;> simp [W,rep,show z ∈ rest J U from zmem]
    rw [same_target he hrep] at hr
    obtain ⟨R,hR⟩ := hr
    exact ⟨c,old e,hc,shell h m hu zmem hc R hR⟩
  obtain ⟨e,he⟩ := card_pos.mp
    (show 0 < (star J z).card by rw [show (star J z).card = 3 from h.cubic _ hz]; decide)
  obtain ⟨c,hc⟩ := other_vertex (mem_star.mp he)
  exact ⟨c,e,hc,primitive_good h hs (not_exists.mp hn) hc⟩

end Cut

namespace Network
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {G : SimpleGraph V}
    {φ : E → J.Edge} {s r t : V} {spoke : Fin 3 → J.Edge}
    {N : Network G J (fun f => ¬ J.Incident f z) φ}

omit [Fintype V] in
lemma Spokes.reindex (H : Spokes N s r t spoke) {a b d : V} (σ : Equiv.Perm (Fin 3))
    (hσ : ∀ k, ![a,b,d] k = ![s,r,t] (σ k)) : Spokes N a b d (spoke ∘ σ) := by
  refine ⟨H.absent,⟨H.complete.1.comp σ.injective,?_⟩,?_⟩
  · intro f
    rw [H.complete.2]
    exact ⟨fun ⟨k,hk⟩ => ⟨σ.symm k,by simp [hk]⟩,fun ⟨k,hk⟩ => ⟨σ k,hk⟩⟩
  intro k
  rw [hσ]
  exact H.endpoint _

theorem three_terminal_cubic (N : Network G J (fun f => ¬ J.Incident f z) φ)
    (h : Cubic3 J) (hs : 4 ≤ J.verts.toFinset.card)
    (H : Spokes N s r t spoke) (hsr : s ≠ r) (hst : s ≠ t) (hrt : r ≠ t) :
    ∃ x y z, OpenTour G s r x ∧ OpenTour G s t y ∧ OpenTour G r t z ∧
      length x + length y + length z ≤ 4 * (Fintype.card V : ℝ) - 6 := by
  obtain ⟨i,_,hi⟩ := H.endpoint 2
  have hz := (vertices h.wf hi).1
  obtain ⟨c,f,hf,X,Y,F,hF⟩ := Cut.good_spoke h (by omega) hz
  obtain ⟨k,rfl⟩ := (H.complete.2 _).mp ((incident_ends hf z).mpr (.inl rfl))
  obtain ⟨j,hj,hj'⟩ := H.endpoint k
  rw [Cut.same_target hj' hf] at hj
  fin_cases k
  · have H' : Spokes N t r s (spoke ∘ Equiv.swap 0 2) :=
      H.reindex _ (by intro k;fin_cases k <;> rfl)
    obtain ⟨a,b,d,ha,hb,hd,hl⟩ := three_family H' (Regular.of3 h) hz
      (show N.base s = some c from hj) hrt.symm hst.symm hsr.symm F hF
    exact ⟨d,b,a,switch hd,switch hb,switch ha,by linarith⟩
  · have H' : Spokes N s t r (spoke ∘ Equiv.swap 1 2) :=
      H.reindex _ (by intro k;fin_cases k <;> rfl)
    obtain ⟨a,b,d,ha,hb,hd,hl⟩ := three_family H' (Regular.of3 h) hz
      (show N.base r = some c from hj) hst hsr hrt.symm F hF
    exact ⟨b,a,d,hb,ha,switch hd,by linarith⟩
  · exact three_family H (Regular.of3 h) hz (show N.base t = some c from hj) hsr hst hrt F hF

end Network
end Gap.Adaptive
