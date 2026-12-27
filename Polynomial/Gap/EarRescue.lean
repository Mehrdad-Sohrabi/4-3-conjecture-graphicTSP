import Gap.EarWheel

/-! # The two-site alternative from the physical pair cut

Color the two open arcs and the complement of the member separately.
The edge supplied by pair safety is either a chord between interiors
or an exterior incidence at a third site. The latter will be isolated
in a private prescription if there are just two main ports.
-/
noncomputable section
namespace Gap.Ear
open Finset Links Contraction Circle
open scoped Classical

lemma arc_reverse {n : ℕ} {p a : Fin n} (hne : p ≠ a) (i : Fin n) :
    i ∈ arc a p ↔ i ∉ arc p a := by
  unfold arc
  rcases lt_or_gt_of_ne hne with h|h <;> simp [h,not_lt_of_ge h.le]

lemma arc_end {n : ℕ} {p a : Fin n} (hne : p ≠ a) : a ∉ arc p a := by
  unfold arc
  rcases lt_or_gt_of_ne hne with h|h <;> simp [h,not_lt_of_ge h.le]

lemma interior {n : ℕ} {p a : Fin n} (hn : 4 ≤ n) (h : ¬ Close p a) :
    ∃ i ∈ arc p a, i ≠ p := by
  obtain ⟨i,hi,hne⟩ := exists_mem_notMem_of_card_lt_card (s := {p}) (t := arc p a)
    (by rw [card_singleton];unfold Close at h;omega)
  exact ⟨i,hi,mt mem_singleton.mpr hne⟩

variable {V : Type} [Fintype V] {M G : SimpleGraph V} {A B : Member M} {x y : V}

namespace Wheel
variable (W : Wheel G A)

lemma rescue (hz : ∃ z, part M z ≠ A) {p a : Fin (fiber A).card} (hne : p ≠ a)
    (hc : ¬ Close p a) :
    W.chord p a ∨ ∃ e, (left e = A ∨ right e = A) ∧ W.port e ≠ p ∧ W.port e ≠ a := by
  by_cases hout : ∃ e, (left e = A ∨ right e = A) ∧ W.port e ≠ p ∧ W.port e ≠ a
  · exact .inr hout
  left
  have closed {i j : V} (hi : part M i = A) (hp : i ≠ W.point p) (ha : i ≠ W.point a)
      (he : G.Adj i j) : part M j = A := by
    by_contra hj
    obtain ⟨e,he,hh⟩ := W.label he.symm hj hi
    have hei : left e = A ∨ right e = A := by
      simp only [Ends.joins,host] at he
      tauto
    apply hout
    refine ⟨e,hei,?_,?_⟩
    · rw [hh]
      exact fun eq => hp ((W.point_pos hi).symm.trans (congrArg W.point eq))
    rw [hh]
    exact fun eq => ha ((W.point_pos hi).symm.trans (congrArg W.point eq))
  let c (x : V) : Fin 3 :=
    if part M x = A then (if W.pos x ∈ arc p a then 0 else 1) else 2
  have inj : Function.Injective W.point := fun _ _ he => W.atPos.injective (Subtype.ext he)
  have hall (k : Fin 3) : ∃ v, v ≠ W.point p ∧ v ≠ W.point a ∧ c v = k := by
    fin_cases k
    · obtain ⟨i,hi,hp⟩ := interior W.large hc
      have ha : i ≠ a := ne_of_mem_of_not_mem hi (arc_end hne)
      exact ⟨_,inj.ne hp,inj.ne ha,by simp [c,W.owner,W.pos_point,hi]⟩
    · obtain ⟨i,hi,ha⟩ := interior (p:=a) (a:=p) W.large
        (fun h => hc (Or.symm h))
      have hp : i ≠ p := ne_of_mem_of_not_mem hi (arc_end hne.symm)
      exact ⟨_,inj.ne hp,inj.ne ha,by simp [c,W.owner,W.pos_point,(arc_reverse hne i).mp hi]⟩
    obtain ⟨z,hz⟩ := hz
    exact ⟨z,fun he => hz (he.symm ▸ W.owner p),fun he => hz (he.symm ▸ W.owner a),
      by simp [c,hz]⟩
  obtain ⟨i,j,hip,hia,hjp,hja,he,hij⟩ :=
    W.safe _ (W.atPos p).property _ (W.atPos a).property c hall
  have hi : part M i = A := by
    by_contra hn
    have hj : part M j ≠ A := fun hh => hn (closed hh hjp hja he.symm)
    exact hij (by simp [c,hn,hj])
  have hj := closed hi hip hia he
  have mk {u v : V} (hu : part M u = A) (hv : part M v = A)
      (hp : u ≠ W.point p) (ha : v ≠ W.point a)
      (hu' : W.pos u ∈ arc p a) (hv' : W.pos v ∉ arc p a) (he : G.Adj u v) :
      W.chord p a :=
    ⟨_,hu',fun h => hp ((W.point_pos hu).symm.trans (congrArg W.point h)),
      _,(arc_reverse hne _).mpr hv',fun h => ha ((W.point_pos hv).symm.trans (congrArg W.point h)),
      by rwa [W.point_pos hu,W.point_pos hv]⟩
  by_cases hi' : W.pos i ∈ arc p a
  · have hj' : W.pos j ∉ arc p a := fun hh => hij (by simp [c,hi,hj,hi',hh])
    exact mk hi hj hip hja hi' hj' he
  have hj' : W.pos j ∈ arc p a := by
    by_contra hh
    exact hij (by simp [c,hi,hj,hi',hh])
  exact mk hj hi hjp hia hj' hi' he.symm

theorem adequate (hg : TwoConnected G) (hz : ∃ z, part M z ≠ A) : Adequate W.rim :=
  ⟨fun _ hs => W.two hg hs,fun _ _ hn hc => W.rescue hz hn hc⟩

end Wheel
end Gap.Ear
