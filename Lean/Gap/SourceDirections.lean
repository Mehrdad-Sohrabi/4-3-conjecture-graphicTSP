import Gap.SourceDeletions

/-! If neither deletion is possible at two chosen corner neighbors,
each internal direction forces one extra unit of boundary. -/
noncomputable section
namespace Gap.Source
open Finset Slots Lines Shore
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {p a c x y : V} {C : Finset V} {effective : V → Prop}

namespace TwoInput
variable (h : TwoInput G p a C effective)
include h

/-- Peel the side of an interior bridge opposite c from a shore S.
The new cut is strictly smaller. All other neighbors of c in S remain. -/
theorem parts (_hc : Inner p a c) (hx : Inner p a x) (hadj : G.Adj c x)
    (h₃ : (neigh G x).card = 3) (hn : ¬ Available G p a c x)
    (S : Finset V) (hp : p ∉ S) (ha : a ∉ S) (hcs : c ∈ S) (hxs : x ∈ S) :
    ∃ T Y, T ∪ Y = S ∧ Disjoint T Y ∧ c ∈ T ∧ x ∈ Y ∧
      d G T + d G Y = d G S + 2 ∧ 3 ≤ d G Y ∧
      ∀ i ∈ T, ∀ j ∈ Y, G.Adj i j → i = c ∧ j = x := by
  have hbad : ¬ Interior (breakAt G c x) p a := fun he => hn (.inl ⟨hx,h₃,he⟩)
  unfold Interior at hbad
  push Not at hbad
  obtain ⟨P,hP,u,v,hu,hv,hsep⟩ := hbad
  have hcx : ¬(P c ↔ P x) := by
    intro h'
    suffices P u ↔ P v by tauto
    apply h.inside P _ _ _ hu hv
    intro i j hi hj he
    by_cases h1 : i = c ∧ j = x
    · grind
    by_cases h2 : i = x ∧ j = c
    · grind
    exact hP i j hi hj ⟨he,h1,h2⟩
  let B := univ.filter fun i => P i ↔ P c
  have hb (i : V) : i ∈ B ↔ (P i ↔ P c) := by simp [B]
  have hcb : c ∈ B := (hb _).mpr Iff.rfl
  have hxb : x ∉ B := fun hx => hcx ((hb _).mp hx).symm
  have hj (i : V) (hi : i ∈ S) : Inner p a i :=
    ⟨ne_of_mem_of_not_mem hi hp,ne_of_mem_of_not_mem hi ha⟩
  have hxs' := mem_inter.mpr ⟨hxs,mem_compl.mpr hxb⟩
  have hl := h.away (S ∩ Bᶜ) (by simp [hp]) (by simp [ha]) x hxs' h₃
  have cross (i) (hi : i ∈ S ∩ B) (j) (hj' : j ∈ S ∩ Bᶜ) (he : G.Adj i j) :
      i = c ∧ j = x := by
    obtain ⟨his,hib⟩ := mem_inter.mp hi
    obtain ⟨hjs,hjb⟩ := mem_inter.mp hj'
    by_contra hn
    have hji : ¬(i = x ∧ j = c) := by grind
    have h' := hP i j (hj i his) (hj j hjs) ⟨he,hn,hji⟩
    exact mem_compl.mp hjb ((hb _).mpr (h'.symm.trans ((hb _).mp hib)))
  have hf : flow G (S ∩ B) (S ∩ Bᶜ) = 1 := by
    unfold flow
    have hcb' := mem_inter.mpr ⟨hcs,hcb⟩
    rw [sum_eq_single_of_mem c hcb',sum_eq_single_of_mem x hxs']
    · simp [m,hadj]
    · exact fun j hj hne => ite_eq_right fun he => hne (cross _ hcb' _ hj he).2
    intro i hi hne
    exact sum_eq_zero fun j hj => ite_eq_right fun he => hne (cross _ hi _ hj he).1

  refine ⟨S ∩ B,S ∩ Bᶜ,by ext; simp,disjoint_compl_right.mono inter_subset_right
    inter_subset_right,mem_inter.mpr ⟨hcs,hcb⟩,hxs',?_,hl,cross⟩
  have := Shore.split G S B
  omega

theorem peel (hc : Inner p a c) (hx : Inner p a x) (hadj : G.Adj c x)
    (h₃ : (neigh G x).card = 3) (hn : ¬ Available G p a c x)
    (S : Finset V) (hp : p ∉ S) (ha : a ∉ S) (hcs : c ∈ S) (hxs : x ∈ S) :
    ∃ T ⊆ S, c ∈ T ∧ d G T < d G S ∧ ∀ y ∈ S, y ≠ x → G.Adj c y → y ∈ T := by

  obtain ⟨T,Y,hS,hd,hct,hxy,ht,hY,hcross⟩ := h.parts hc hx hadj h₃ hn S hp ha hcs hxs
  subst S
  refine ⟨T,subset_union_left,hct,by omega,?_⟩
  intro y hy hyx he
  exact (mem_union.mp hy).resolve_right fun hy' => hyx (hcross c hct y hy' he).2

theorem total :
    d G ({p,a} : Finset V) = (neigh G p).card + (neigh G a).card -
      2 * (if G.Adj p a then 1 else 0) := by
  have hd : Disjoint ({p} : Finset V) {a} := by simp [h.ne]
  have ht := partition G hd
  simp only [Shore.singleton,singleton_union,flow,sum_singleton,m] at ht
  omega

theorem sole_terminal (hx : ¬ Inner p a x) (hn : ¬ Available G p a c x) :
    G.Adj p a ∧ (neigh G x).card = 2 := by
  have aux (i j : V) (hi : i = x) (hn' : i ≠ j)
      (hmem : ∀ y, y ≠ i → y ≠ j → Inner p a y) :
      G.Adj i j ∧ (neigh G x).card = 2 := by
    subst i
    have hs : neigh G x ⊆ {j,c} := by
      intro y hy
      have he := mem_neigh.mp hy
      by_cases hyj : y = j
      · simp [hyj]
      have hcy : y = c := by
        by_contra hcy
        exact hn (.inr ⟨hx,y,hmem y he.ne.symm hyj,hcy,he⟩)
      simp [hcy]
    have h₂ := h.degree x j hn'
    have hu : ({j,c} : Finset V).card ≤ 2 := by
      by_cases hj : j = c <;> simp [hj]
    have hcard := card_le_card hs
    have he := eq_of_subset_of_card_le hs (by omega)
    exact ⟨mem_neigh.mp (by rw [he]; simp),by omega⟩
  by_cases hp : x = p
  · exact aux p a hp.symm h.ne (fun _ h₁ h₂ => ⟨h₁,h₂⟩)
  have ha : x = a := by by_contra hh; exact hx ⟨hp,hh⟩
  obtain ⟨ht,hd⟩ := aux a p ha.symm h.ne.symm (fun _ h₁ h₂ => ⟨h₂,h₁⟩)
  exact ⟨ht.symm,hd⟩

end TwoInput
end Gap.Source
