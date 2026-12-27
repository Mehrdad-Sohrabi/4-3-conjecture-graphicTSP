import Gap.SourceMobileNarrow

/-! Prepare a source inside a chosen active or inactive minimal shore.
Any deletions are internal to that shore and preserve all other shores. -/
noncomputable section
namespace Gap.Source
open Finset Sum Labelled Circle.Stem Slots Terminal
open scoped Classical
variable {X V D E : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    [Fintype E] [Fintype D] {G : SimpleGraph V} {p c a : V} {A B : E → V} {f : V → ℕ}
    {L : Exterior X V D} {d : D} {Z : Finset V}

open Shore Lines
variable {H : SimpleGraph V} {U Y T S F : Finset V} {u v : V}

def Change (G H : SimpleGraph V) (Z : Finset V) : Prop :=
  H ≤ G ∧ ∀ i j, G.Adj i j → ¬ (i ∈ Z ∧ j ∈ Z) → H.Adj i j

namespace Change
variable (h : Change G H Z)
include h

omit [DecidableEq V] in
theorem neigh_eq (hu : u ∉ Z) : neigh H u = neigh G u := by
  ext j
  rw [mem_neigh,mem_neigh]
  exact ⟨fun he => h.1 he,fun he => h.2 _ _ he (fun hs => hu hs.1)⟩

lemma cut (hd : Disjoint Z Y) : Shore.d H Y = Shore.d G Y := by
  unfold Shore.d Gap.cut
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j _
  have hx : H.Adj i j ↔ G.Adj i j := by
    simpa [mem_neigh] using (Finset.ext_iff.mp (h.neigh_eq (disjoint_right.mp hd hi)) j)
  simp [m,hx]

lemma minimal (hb : ConnectedOn H univ 2) (hd : Disjoint Z Y) (hy : MinimalShore G Y) :
    MinimalShore H Y := by
  refine ⟨hb,hy.proper,(h.cut hd).trans hy.size,?_⟩
  intro T ht i hi hc
  rw [h.neigh_eq (disjoint_right.mp hd (ht.1 hi))] at hc
  rw [h.cut (hd.mono_right ht.1)]
  exact hy.minimal _ ht _ hi hc

lemma cut_self : Shore.d H Z = Shore.d G Z := by
  unfold Shore.d Gap.cut
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j hj
  have hx : H.Adj i j ↔ G.Adj i j := by
    exact ⟨fun he => h.1 he,fun he => h.2 _ _ he (fun hs => mem_compl.mp hj hs.2)⟩
  simp [m,hx]

end Change

theorem flat (hb : ConnectedOn H univ 2) (hz : Shore.d H Z = 2)
    (P : V → Prop) (hP : ∀ i ∈ Z, ∀ j ∈ Z, H.Adj i j → (P i ↔ P j)) :
    ∀ i ∈ Z, ∀ j ∈ Z, P i ↔ P j := by
  intro i hi j hj
  by_contra hn
  let M := univ.filter (fun v => P i ↔ P v)
  have hi' : i ∈ M := by simp [M]
  have hj' : j ∉ M := by simpa [M]
  have h₁ := hb (Z ∩ M) i (mem_univ _) (by simp [hi,hi']) j (mem_univ _) (by simp [hj'])
  have h₂ := hb (Z ∩ Mᶜ) j (mem_univ _) (by simp [hj,hj']) i (mem_univ _) (by simp [hi'])
  have h₃ := Shore.split H Z M
  have h₄ : flow H (Z ∩ M) (Z ∩ Mᶜ) = 0 := by
    apply sum_eq_zero
    intro u hu
    apply sum_eq_zero
    intro v hv
    obtain ⟨hu,hu'⟩ := mem_inter.mp hu
    obtain ⟨hv,hv'⟩ := mem_inter.mp hv
    exact ite_eq_right fun he => mem_compl.mp hv' (mem_filter.mpr
      ⟨mem_univ _,((mem_filter.mp hu').2).trans (hP _ hu _ hv he)⟩)
  omega

theorem Slice.contains (hu : Slice G p a U) (hz : MinimalShore G Z)
    (hp : p ∉ Z) (ha : a ∉ Z) (hc : c ∈ U) (hc' : c ∈ Z) : Z ⊆ U := by
  have hi (i) (hi : i ∈ Z) : Inner p a i :=
    ⟨ne_of_mem_of_not_mem hi hp,ne_of_mem_of_not_mem hi ha⟩
  intro i him
  exact (flat hz.base hz.size (· ∈ U) (fun i hi' j hj e =>
      ⟨fun h => hu.closed i h j (hi j hj) e,
       fun h => hu.closed j h i (hi i hi') e.symm⟩) c hc' i him).mp hc

theorem Change.slice (h : Change G H Z) (hb : ConnectedOn H univ 2)
    (hz : Shore.d G Z = 2) (hu : Slice G p a U) (hs : Z ⊆ U) :
    Slice H p a U := by
  refine ⟨hu.inside,fun i hi j hj e => hu.closed i hi j hj (h.1 e),?_⟩
  intro P hP
  apply hu.connected P
  intro i hi j hj e
  by_cases ht : i ∈ Z ∧ j ∈ Z
  · exact flat hb (h.cut_self.trans hz) P (fun _ hi' _ hj' => hP _ (hs hi') _ (hs hj'))
      i ht.1 j ht.2
  exact hP _ hi _ hj (h.2 _ _ e ht)

theorem Change.region (h : Change G H Z) (hb : ConnectedOn H univ 2)
    (hz : Shore.d G Z = 2) (hi : Interior G p a) (hp : p ∉ Z) (ha : a ∉ Z) :
    Interior H p a := by
  have hin (i) (hi : i ∈ Z) : Inner p a i :=
    ⟨ne_of_mem_of_not_mem hi hp,ne_of_mem_of_not_mem hi ha⟩
  intro P hP
  apply hi P
  intro i j hui huj e
  by_cases ht : i ∈ Z ∧ j ∈ Z
  · exact flat hb (h.cut_self.trans hz) P
      (fun _ hi' _ hj' => hP _ _ (hin _ hi') (hin _ hj')) i ht.1 j ht.2
  exact hP _ _ hui huj (h.2 _ _ e ht)

theorem MinimalShore.localize (h : MinimalShore G Z)
    {A : V → Prop}
    (hd : Subcubic G)
    (hp : ∀ i ∈ Z, (neigh G i).card = 3 →
      ∃ j ∈ F, ∃ k ∈ F, j ≠ k ∧ G.Adj i j ∧ G.Adj i k)
    (ha : ∀ i ∈ Z, i ∈ F → (neigh G i).card = 2 → A i)
    (he : ∃ i ∈ Z, A i) :
    ∃ H, Change G H Z ∧ ConnectedOn H univ 2 ∧ ∃ c ∈ Z, (neigh H c).card = 2 ∧ A c := by
  by_cases hu : ∃ i ∈ Z, (neigh G i).card = 2 ∧ A i
  · exact ⟨G,⟨le_rfl,fun _ _ he _ => he⟩,h.base,hu⟩
  obtain ⟨x,hx⟩ : ∃ x, x ∉ Z := by by_contra! hh; exact h.proper (eq_univ_of_forall hh)
  have cub (i) (hi : i ∈ Z) (h₀ : (neigh G i).card = 2 → A i) : (neigh G i).card = 3 := by
    have hl := h.base {i} i (mem_univ _) (mem_singleton_self _) x (mem_univ _)
      (by simpa using (ne_of_mem_of_not_mem hi hx).symm)
    rw [Shore.singleton] at hl
    have hh : (neigh G i).card ≤ 3 := hd i
    have hn : (neigh G i).card ≠ 2 := fun h₂ => hu ⟨i,hi,h₂,h₀ h₂⟩
    omega
  obtain ⟨v,hv,he⟩ := he
  have hc := cub v hv (fun _ => he)
  obtain ⟨u,hu',hu,hadj⟩ := h.retained hv hc (hp _ hv hc)
  have hs := h.safe hv hu hc (cub u hu (ha _ hu hu'))
  refine ⟨Lines.breakAt G v u,⟨break_le _ _ _,?_⟩,hs.delete h.base hadj,v,hv,
    by rw [← Shore.singleton,ends hadj (by rwa [Shore.singleton])],he⟩
  exact fun _ _ hij hn => ⟨hij,by grind,by grind⟩

end Gap.Source

