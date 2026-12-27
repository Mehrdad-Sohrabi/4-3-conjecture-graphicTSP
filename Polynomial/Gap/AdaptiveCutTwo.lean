import Gap.AdaptiveBipolar
import Gap.AdaptiveFlexibleTerminal

/-! # The full strict two-terminal bound for three-edge-connected kernels -/
noncomputable section
namespace Gap.Adaptive
open Finset GraphicTSP GraphicTSP.Matching Obstruction Peripheral Flexible
open scoped Classical
variable {J : MGraph} {U : Finset ℕ} {u z c i : ℕ} {b : J.Edge}

namespace Cut

def Good (J : MGraph) (z c : ℕ) :=
  ∃ (X Y : Type) (F : Family J z c X Y), Favourable F.C F.D

theorem shell (h : Cubic3 J) (m : Minimal J U) (hu : u ∈ U) (hz : z ∈ rest J U)
    (hb : Joins b z c)
    (R : Placement (graph J (rest J U) u) z (rep (rest J U) u c))
    (hR : u = rep (rest J U) u c ∨
      (outgoing (graph J (rest J U) u) R.rank u).card = 1) : Good J z c := by
  have hc := (vertices h.wf hb).2.1
  by_cases ht : c ∈ U
  · have hr := (rep_eq hu hc).mpr ht
    have hi := (incident_ends hb z).mpr (.inl rfl)
    obtain ⟨f,hf⟩ := exists_old u (local_touch hz hi)
    have hit : (graph J (rest J U) u).Incident f u := by
      rw [hub_incident (away J hu),hf,boundary_complement h.wf]
      exact mem_filter.mpr ⟨mem_univ _,InducedRim.cross (Or.symm hb) ht (mem_sdiff.mp hz).2⟩
    obtain ⟨k,⟨L⟩⟩ := exterior h hu hz R f hit
      (fun e _ => iff_of_false (fun he => R.low e (he.trans hr.symm)) (fun hh => hh.2 ht))
      (fun _ => hf.symm ▸ (incident_ends hb c).mpr (.inr rfl))
    exact L.family h m
  have hn := hR.resolve_left (fun h' => ht ((rep_eq hu hc).mp h'.symm))
  obtain ⟨f,hf⟩ := card_eq_one.mp hn
  have hf' := out_le (show f ∈ outgoing _ R.rank u from hf.symm ▸ mem_singleton_self _)
  obtain ⟨k,⟨L⟩⟩ := exterior h hu hz R f (mem_star.mp hf')
    (fun e _ => by rw [← mem_out,hf,mem_singleton]; simp [ht]) (fun hh => (ht hh).elim)
  exact L.family h m

lemma primitive_good (h : Cubic3 J) (hs : 3 ≤ J.verts.toFinset.card)
    (hn : ∀ U, ¬ ThreeShore J U) (hb : Joins b z c) : Good J z c := by
  obtain ⟨S,T,A,P,K,hgood⟩ := Flexible.adaptive (h.primitive hn) (h.simple hs) h.three hb
  let F : Family J z c (Meet S z) (Fork T c) := {
    C := fun x => (K.C x).toTurn
    D := fun y => (K.D y).toTurn
    place := fun x y => ⟨P.rank x y,P.down x y A,P.first_iff x y A,P.not_last x y A,
      fun _ hi => P.sizes x y A hi⟩
    baseline := fun f => coefficient P f + bonus K f
    rule := fun x y => P.balance K x y A }
  exact ⟨_,_,F,hgood⟩

theorem either_good (h : Cubic3 J) (hs : 3 ≤ J.verts.toFinset.card)
    (hb : Joins b z c) : Good J z c ∨ Good J c z := by
  by_cases hn : ∃ U, ThreeShore J U
  · obtain ⟨U,m,hz'⟩ := select h.wf z hn
    obtain ⟨u,hu⟩ := card_pos.mp (show 0 < U.card by have := m.shore.2.1; omega)
    let W := rest J U
    let K := graph J W u
    let d := rep W u c
    have H := contract h (reverse h.wf m.shore) (away J hu)
    obtain ⟨hz,hc,hne⟩ := vertices h.wf hb
    have zmem : z ∈ W := mem_sdiff.mpr ⟨List.mem_toFinset.mpr hz,hz'⟩
    have hd : d ∈ K.verts := by
      rw [mem_graph]
      unfold d rep
      split <;> tauto
    have hzd : z ≠ d := fun he => hne ((rep_other hu zmem _).mp he.symm).symm
    rcases select_order H ((mem_graph z).mpr (.inr zmem)) hd hzd
      ((mem_graph u).mpr (.inl rfl)) (ne_of_mem_of_not_mem hu hz') with ⟨R,hR⟩|⟨huc,R,hR⟩
    · exact Or.inl (shell h m hu zmem hb R hR)
    have hc' : c ∈ W := mem_sdiff.mpr ⟨List.mem_toFinset.mpr hc,
      fun hi => huc ((rep_eq hu hc).mpr hi).symm⟩
    have eq : d = c := ite_eq_left hc'
    have eq' : rep W u z = z := ite_eq_left zmem
    obtain ⟨R',hr⟩ : ∃ S : Placement K c (rep W u z), (outgoing K S.rank u).card = 1 := by
      rw [eq',← eq]
      exact ⟨R,hR⟩
    exact Or.inr (shell h m hu hc' (Or.symm hb) R' (Or.inr hr))
  exact Or.inl (primitive_good h hs (not_exists.mp hn) hb)

end Cut

namespace Network
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {G : SimpleGraph V}
    {φ : E → J.Edge} {s r t : V} {o : V → V → ℕ}

lemma switch (h : OpenTour G t s o) : OpenTour G s t o :=
  {h with odd := fun v => (h.odd v).trans or_comm}

theorem two_terminal_cubic (N : Network G J (· ≠ b) φ)
    (h : Cubic3 J) (hs : 4 ≤ J.verts.toFinset.card)
    (hb : Joins b z c) (hstart : N.base s = some z) (hend : N.base t = some c) :
    ∃ a o, Tour G a ∧ OpenTour G s t o ∧
      length a + 2 * length o ≤ 4 * (Fintype.card V : ℝ) - 6 := by
  rcases Cut.either_good h (by omega) hb with ⟨X,Y,F,hF⟩|⟨X,Y,F,hF⟩
  · exact two_family N (Regular.of3 h) hb hstart hend F hF
  obtain ⟨a,o,ha,ho,hle⟩ := two_family N (Regular.of3 h) (Or.symm hb) hend hstart F hF
  exact ⟨a,o,ha,switch ho,hle⟩

end Network
end Gap.Adaptive
