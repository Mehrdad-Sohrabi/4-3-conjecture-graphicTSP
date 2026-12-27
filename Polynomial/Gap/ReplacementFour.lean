import Gap.ReplacementShore

/-!
# A four-vertex cubic shore suffices for the strict saving

After suppression, a single four-vertex shore with two interior cubic
vertices suffices. The proof exhibits the long path on the shore itself
and then applies the two-edge replacement on the original host.
-/
noncomputable section
namespace Gap.Replacement
open Finset Slots
open scoped Classical
variable {X : Type} [Fintype X] [DecidableEq X] {G : SimpleGraph X}
    {a b u v s t : X}

private theorem strict_four (hn : Fintype.card X = 4) (huv : u ≠ v)
    (hc : ∀ i, i ≠ u → i ≠ v → ∀ j, i ≠ j → G.Adj i j) :
    ∃ c o, Tour G c ∧ OpenTour G u v o ∧
      length c + 2 * length o ≤ 4 * (Fintype.card X : ℝ) - 6 := by
  obtain ⟨p,q,hpq,h⟩ := card_eq_two.mp
    (show ({u,v} : Finset X)ᶜ.card = 2 by rw [card_compl,card_pair huv,hn])
  have hp : p ≠ u ∧ p ≠ v := by
    have hm : p ∈ ({u,v} : Finset X)ᶜ := by rw [h];simp
    simpa using hm
  have hq : q ≠ u ∧ q ≠ v := by
    have hm : q ∈ ({u,v} : Finset X)ᶜ := by rw [h];simp
    simpa using hm
  have hg : TwoConnected G := by
    rintro r A hr ⟨i,hi⟩ ⟨j,hj,hjr⟩
    have ex : ∃ z, z ≠ r ∧ z ≠ u ∧ z ≠ v := by
      by_cases h : p = r
      · exact ⟨q,h ▸ hpq.symm,hq⟩
      exact ⟨p,h,hp⟩
    obtain ⟨z,hzr,hzu,hzv⟩ := ex
    by_cases hz : z ∈ A
    · exact ⟨z,hz,j,hj,hjr,hc z hzu hzv j (ne_of_mem_of_not_mem hz hj)⟩
    exact ⟨i,hi,z,hz,hzr,(hc z hzu hzv i (ne_of_mem_of_not_mem hi hz).symm).symm⟩
  have hd : Subcubic G := by
    intro i
    have hlt := card_lt_univ_of_notMem (s:=neigh G i) (x:=i) (by simp)
    change (neigh G i).card ≤ 3
    omega
  let P : G.Walk u v := .cons (hc p hp.1 hp.2 u hp.1).symm
    (.cons (hc p hp.1 hp.2 q hpq) (.cons (hc q hq.1 hq.2 v hq.2) .nil))
  apply two_terminal_strict_long_path hg hd.oneHigh huv P
  · simp [SimpleGraph.Walk.isPath_def,P,hpq,huv,hp.1.symm,hp.2,hq.1.symm,hq.2]
  · norm_num [P,hn]

/-- A direct graph-level criterion for (3). The inner shore has four
vertices. Both vertices away from the two boundary sites are cubic. -/
theorem shore_four (hg : TwoConnected G) (hd : Subcubic G) (hst : s ≠ t)
    (hs : (neigh G s).card ≤ 2)
    (S : Finset X) (ha : a ∉ S) (hb : b ∉ S) (hu : u ∈ S) (hv : v ∈ S)
    (hs' : s ∉ S) (ht : t ∉ S) (huv : u ≠ v)
    (hl : G.Adj a u) (hr : G.Adj b v)
    (hcut : ∀ i ∉ S, ∀ j ∈ S, G.Adj i j → (i = a ∧ j = u) ∨ (i = b ∧ j = v))
    (hn : S.card = 4)
    (hc : ∀ i ∈ S, i ≠ u → i ≠ v → (neigh G i).card = 3) :
    ∃ c o, Tour G c ∧ OpenTour G s t o ∧
      length c + 2 * length o ≤ 4 * (Fintype.card X : ℝ) - 6 := by
  apply shore hg hd hst hs S ha hb hu hv hs' ht huv hl hr hcut
  rw [← Fintype.card_coe]
  apply strict_four (by rwa [Fintype.card_coe]) (fun he => huv (congrArg Subtype.val he))
  intro i hiu hiv j hij
  have h₁ : i.val ≠ u := fun he => hiu (Subtype.ext he)
  have h₂ : i.val ≠ v := fun he => hiv (Subtype.ext he)
  have sub : neigh G i.val ⊆ S.erase i.val := by
    intro k hk
    have he := mem_neigh.mp hk
    refine mem_erase.mpr ⟨he.ne.symm,?_⟩
    exact by_contra fun h =>
      (hcut k h _ i.property he.symm).elim (fun h => h₁ h.2) (fun h => h₂ h.2)
  have he := eq_of_subset_of_card_le sub (by
    rw [card_erase_of_mem i.property,hn,hc _ i.property h₁ h₂])
  change G.Adj i.val j.val
  rw [← mem_neigh,he]
  exact mem_erase.mpr ⟨fun hj => hij (Subtype.ext hj.symm),j.property⟩

end Gap.Replacement
