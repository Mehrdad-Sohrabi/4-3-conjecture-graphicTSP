import Gap.SourceCases

/-!
# A host-graph formulation of the one-site criterion

Only one effective site needs to be exhibited. Reversing its exterior
witness gives a second site if the first one is the sink.
-/
noncomputable section
namespace Gap.Source
open Finset Slots
open scoped Classical
variable {X V D : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    [Fintype D] {G : SimpleGraph V} {p : V} {L : Exterior X V D} {C : Finset V}

omit [Fintype V] [Fintype X] [Fintype D] [DecidableEq V] in
theorem Exterior.Effective.another {i : V} (h : L.Effective i) :
    ∃ j, j ≠ i ∧ L.Effective j := by
  obtain ⟨e,d,x,y,he,hd,hx,hy,ho⟩ := h
  exact ⟨L.site d,hd,d,e,y,x,rfl,fun h' => hd (h'.symm.trans he),hy,hx,
    fun S hs => (ho S hs).symm⟩

theorem base (hg : G.Connected) (hb : Bridgeless G) : Shore.ConnectedOn G univ 2 := by
  intro S i _ hi j _ hj
  obtain ⟨x,hx,y,hy,he⟩ := Forest.crossing hg hi
    (fun hs => hj (by rw [hs]; simp))
  obtain ⟨u,hu,v,hv,hf,hne⟩ := hb S x y hx hy he
  have hit (a b : V) (hab : G.Adj a b) (ha : a ∈ S) (hb : b ∉ S) :
      (a,b) ∈ S ×ˢ Sᶜ ∧ Shore.m G a b = 1 :=
    ⟨mem_product.mpr ⟨ha,mem_compl.mpr hb⟩,by simp [Shore.m,hab]⟩
  have h₁ := hit _ _ he hx hy
  have h₂ := hit _ _ hf hu hv
  have hsub : ({(x,y),(u,v)} : Finset (V × V)) ⊆ S ×ˢ Sᶜ :=
    insert_subset h₁.1 (singleton_subset_iff.mpr h₂.1)
  have hneq : (x,y) ≠ (u,v) := by grind
  change 2 ≤ ∑ i ∈ S, ∑ j ∈ Sᶜ, Shore.m G i j
  rw [← sum_product']
  apply le_trans _ (sum_le_sum_of_subset (f:=fun ij => Shore.m G ij.1 ij.2) hsub)
  rw [sum_pair hneq]
  exact le_of_eq (congrArg₂ Nat.add h₁.2.symm h₂.2.symm)

omit [Fintype X] [Fintype D] in
/-- The one-site case is valid for any number of incidences at any
physical site, including sites with no exterior edge. -/
theorem criterion (hg : G.Connected) (hb : Bridgeless G) (hd : Subcubic G)
    (hpair : ∀ i, (neigh G i).card = 3 →
      ∃ j ∈ C, ∃ k ∈ C, j ≠ k ∧ G.Adj i j ∧ G.Adj i k)
    (hactive : ∀ i ∈ C, (neigh G i).card = 2 → L.Effective i)
    (haway : ∀ S : Finset V, p ∉ S → ∀ i ∈ S, (neigh G i).card = 3 → Shore.d G S ≠ 2)
    (he : ∃ i, L.Effective i) : Input G p C L.Effective := by
  refine ⟨base hg hb,hd,hpair,hactive,haway,?_⟩
  obtain ⟨i,hi⟩ := he
  by_cases hip : i = p
  · subst i; exact hi.another
  exact ⟨i,hip,hi⟩

omit [Fintype X] in
/-- Charging the physical edge to the exit account counts its selected
incidence once. The other exterior labels are left unaltered. -/
theorem Outcome.exit_parity {e : D} {B : D → Bool} {m : V → V → ℕ}
    (h : Outcome G L B m) (he : Exit L p e) :
    Even (deg m p + Circle.reserved (B e) +
      (((Labelled.inc L.a L.b L.z).erase e).filter fun d => L.site d = p ∧ B d).card) := by
  have ht := h.parity p
  rw [Exterior.load,card_filter,← sum_erase_add _ _ he.incident,he.site,Nat.even_iff] at ht
  rw [card_filter,Nat.even_iff]
  cases h' : B e <;> simp [h',Circle.reserved] at ht ⊢ <;> omega

end Gap.Source
