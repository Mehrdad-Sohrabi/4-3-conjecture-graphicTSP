import Gap.AdaptiveSwitch

/-! # A switch of the deleted edge forces a red triangle -/
noncomputable section
namespace Gap.Adaptive.TwoRings
open Finset Labelled Terminal Source Slots Shore Lines
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G F : SimpleGraph V}
    {p a x y i j b c : V} {C : Finset V} {q : V → V} {f g : V → V → Bool}
variable (h : TwoRings G p a C F) (u : Pick F p x b) (he : F.Adj a y)
    (t : Tint G F C p a x y q f) (r : Tint G F C p a b y q g)

include h u he t r in
lemma small : d G (changed q f g) ≤ 2 := by
  let S := changed q f g
  have hsel (i) (hi : i ∈ C) : i ∈ S ↔ F.Reachable p i ∧ i ≠ p ∧ i ≠ x ∧ i ≠ b :=
    h.selected u he t r hi
  have hp : p ∉ S := fun hm => ((hsel _ h.pc).mp hm).2.1 rfl
  have hx : x ∉ S := fun hm => ((hsel _ (h.red _ _ u.cut.symm)).mp hm).2.2.1 rfl
  have hb : b ∉ S := fun hm => ((hsel _ (h.red _ _ u.keep.symm)).mp hm).2.2.2 rfl
  have red (i) (hi : i ∉ S) (j) (hj : j ∈ S) (hij : G.Adj i j) : F.Adj i j :=
    by_contra fun hn => hi ((same_arm t r (show (G \ F).Adj i j from ⟨hij,hn⟩)).mpr hj)
  have out (i) (hi : i ∉ S) (j) (hj : j ∈ S) (hij : G.Adj i j) : i = x ∨ i = b := by
    have e := red _ hi _ hj hij
    have hr := ((hsel _ (h.red _ _ e.symm)).mp hj).1.trans e.symm.reachable
    have hn : i ≠ p := by
      rintro rfl
      exact (h.options u e).elim (ne_of_mem_of_not_mem hj hx) (ne_of_mem_of_not_mem hj hb)
    exact by_contra fun hn' => hi ((hsel _ (h.red _ _ e)).mpr ⟨hr,hn,
      fun e => hn' (.inl e),fun e => hn' (.inr e)⟩)
  have bound (i) (hi : i ∉ S) (hei : F.Adj p i) : ∑ j ∈ S, m G i j ≤ 1 := by
    have hh : S.filter (G.Adj i) ⊆ (neigh F i).erase p := by
      intro j hj
      obtain ⟨hj,e⟩ := mem_filter.mp hj
      exact mem_erase.mpr ⟨ne_of_mem_of_not_mem hj hp,mem_neigh.mpr (red _ hi _ hj e)⟩
    have hk := card_le_card hh
    rw [card_filter,card_erase_of_mem (mem_neigh.mpr hei.symm),h.two _ (h.red _ _ hei.symm)] at hk
    exact hk
  have hs : ({x,b} : Finset V) ⊆ Sᶜ :=
    insert_subset (mem_compl.mpr hx) (singleton_subset_iff.mpr (mem_compl.mpr hb))
  change d G S ≤ 2
  rw [← Shore.flip,Shore.d,cut,compl_compl,← sum_subset hs]
  · rw [sum_pair u.ne]
    exact Nat.add_le_add (bound _ hx u.cut) (bound _ hb u.keep)
  intro i hi hn
  apply sum_eq_zero
  intro j hj
  exact ite_eq_right fun e => hn (by simpa using out i (mem_compl.mp hi) _ hj e)

include h u

lemma three (hn : ¬ Strict G p a) (hr : F.Reachable p i) : i = p ∨ i = x ∨ i = b := by
  obtain ⟨q,hq⟩ := h.arms
  obtain ⟨y,c,g,_⟩ := h.rev.choose
  obtain ⟨f,t⟩ := h.tint u.cut g.cut hq hn
  obtain ⟨w,r⟩ := h.tint u.keep g.cut hq hn
  have hs := h.small u g.cut t r
  have hh (i) (hi : i ∈ C) := h.selected u g.cut t r hi
  have hp : p ∉ changed q f w := fun he => ((hh _ h.pc).mp he).2.1 rfl
  have ha : a ∉ changed q f w := fun he => h.apart ((hh _ h.ac).mp he).1
  have hi := h.part h.pc (orbit_mem.mpr hr)
  by_contra! hne
  have hm := (hh _ hi).mpr ⟨hr,hne⟩
  have := h.third _ hp ha _ hm (h.all i hi)
  omega

lemma triangle (hn : ¬ Strict G p a) : F.Adj x b := by
  obtain ⟨i,j,hne,he,hf⟩ := h.two_neighbours (h.red _ _ u.cut.symm)
  have h₁ := (h.three u hn (u.cut.reachable.trans he.reachable))
  have h₂ := (h.three u hn (u.cut.reachable.trans hf.reachable))
  have := he.ne
  have := hf.ne
  have hh : i = b ∨ j = b := by grind
  exact hh.elim (fun e => e ▸ he) (fun e => e ▸ hf)

end Gap.Adaptive.TwoRings
