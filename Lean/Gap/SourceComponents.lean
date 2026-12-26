import Gap.SourceOpposite

/-!
# Interior components and their attachment counts

All arguments before the construction of the order concern the original
simple graph, including the vertices of path components.
-/
noncomputable section
namespace Gap.Source
open Finset Slots Lines Shore
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V]
    {G H : SimpleGraph V} {p c a x y : V} {C U Y S : Finset V} {eff : V → Prop}

structure Components (G : SimpleGraph V) (p a : V) (C : Finset V) (effective : V → Prop) :
    Prop where
  ne : p ≠ a
  base : ConnectedOn G univ 2
  cubic : Subcubic G
  pair : ∀ i, (neigh G i).card = 3 →
    ∃ j ∈ C, ∃ k ∈ C, j ≠ k ∧ G.Adj i j ∧ G.Adj i k
  active : ∀ i ∈ C, (neigh G i).card = 2 → effective i
  away : ∀ S : Finset V, p ∉ S → a ∉ S →
    ∀ i ∈ S, (neigh G i).card = 3 → 3 ≤ Shore.d G S

theorem Components.rev (h : Components G p a C eff) : Components G a p C eff :=
  ⟨h.ne.symm,h.base,h.cubic,h.pair,h.active,fun S ha hp => h.away S hp ha⟩

theorem Components.joined (h : Components G p a C eff) (hi : Interior G p a)
    (hs : ∃ i, Inner p a i ∧ eff i) : TwoInput G p a C eff :=
  ⟨h.ne,h.base,h.cubic,hi,h.pair,h.active,h.away,hs⟩

namespace Slice

omit [DecidableEq V] in
theorem exists_of_inner (G : SimpleGraph V) (hc : Inner p a c) :
    ∃ U, Slice G p a U ∧ c ∈ U := by
  classical
  let R := fun P : V → Prop =>
    ∀ i j, Inner p a i → Inner p a j → G.Adj i j → (P i ↔ P j)
  let U := univ.filter fun i => Inner p a i ∧ ∀ P, R P → (P i ↔ P c)
  have mem (i) : i ∈ U ↔ Inner p a i ∧ ∀ P, R P → (P i ↔ P c) := by simp [U]
  have hc' := (mem _).mpr ⟨hc,fun _ _ => Iff.rfl⟩
  have close (i) (hi : i ∈ U) (j) (hj : Inner p a j) (he : G.Adj i j) : j ∈ U := by
    obtain ⟨hi,h⟩ := (mem _).mp hi
    exact (mem _).mpr ⟨hj,fun P hP => (hP _ _ hi hj he).symm.trans (h P hP)⟩
  refine ⟨U,⟨fun i hi => ((mem i).mp hi).1,close,?_⟩,hc'⟩
  intro P hP i hi j hj
  let Q := fun i => i ∈ U ∧ P i
  have hQ : R Q := by
    intro i j hii hjj he
    by_cases hi : i ∈ U
    · have hj := close _ hi _ hjj he
      simpa [Q,hi,hj] using hP i hi j hj he
    have hj : j ∉ U := fun h => hi (close _ h _ hii he.symm)
    simp [Q,hi,hj]
  simpa [Q,hi,hj] using (((mem _).mp hi).2 Q hQ).trans (((mem _).mp hj).2 Q hQ).symm

omit [DecidableEq V] in
theorem other (h : Slice G p a U) (hn : ¬ Interior G p a) :
    ∃ Y, Slice G p a Y ∧ Y.Nonempty ∧ Disjoint U Y := by
  have ex : ∃ y, Inner p a y ∧ y ∉ U := by
    by_contra! he
    exact hn (fun P hp i j hi hj =>
      h.connected P (fun u hu v hv => hp _ _ (h.inside u hu) (h.inside v hv))
        _ (he i hi) _ (he j hj))
  obtain ⟨y,hy,ho⟩ := ex
  obtain ⟨Y,hY,hy'⟩ := exists_of_inner G hy
  refine ⟨Y,hY,⟨y,hy'⟩,disjoint_left.mpr ?_⟩
  intro i hi hi'
  have he := hY.connected (fun u => u ∈ U) (fun u hu v hv hadj =>
    ⟨fun hu' => h.closed u hu' v (hY.inside v hv) hadj,
     fun hv' => h.closed v hv' u (hY.inside u hu) hadj.symm⟩) i hi' y hy'
  exact ho (he.mp hi)

theorem boundary (h : Slice G p a U) (hne : p ≠ a) :
    d G U = (neigh G p ∩ U).card + (neigh G a ∩ U).card := by
  rw [← contacts hne]
  let T := Uᶜ \ {p,a}
  have eq : Uᶜ = {p,a} ∪ T := by
    ext j
    have hi := h.inside j
    unfold Inner at hi
    simp [T]; tauto
  have hd : Disjoint ({p,a} : Finset V) T := by simp [T]
  have hz : flow G U T = 0 := by
    apply sum_eq_zero
    intro i hi
    apply sum_eq_zero
    intro j hj
    have hm : j ∉ U ∧ Inner p a j := by simpa [T,Inner] using hj
    exact ite_eq_right fun he => hm.1 (h.closed i hi j hm.2 he)
  change flow G U Uᶜ = _
  rw [eq,union_right G hd,hz,add_zero]

theorem bounds (h : Slice G p a U) (hg : Components G p a C eff)
    (hs : U.Nonempty) (hY : Slice G p a Y) (hn : Y.Nonempty) (hd : Disjoint U Y) :
    1 ≤ (neigh G p ∩ U).card ∧ (neigh G p ∩ U).card ≤ 2 ∧
      (2 ≤ (neigh G p ∩ U).card → (neigh G p \ U).card = 1 ∧ (neigh G p).card = 3) := by
  have hc := Shore.nonseparable hg.base hg.cubic
  have hp := card_pos.mpr (h.attached hc hg.ne hs)
  obtain ⟨i,hi⟩ := hY.attached hc hg.ne hn
  obtain ⟨he,hi⟩ := mem_inter.mp hi
  have hy := card_pos.mpr (show (neigh G p \ U).Nonempty from
    ⟨i,mem_sdiff.mpr ⟨he,disjoint_right.mp hd hi⟩⟩)
  have := card_inter_add_card_sdiff (neigh G p) U
  have hu : (neigh G p).card ≤ 3 := hg.cubic p
  omega

end Slice
end Gap.Source
