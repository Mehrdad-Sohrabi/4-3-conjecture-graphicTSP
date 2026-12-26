import Gap.SourceSecond

/-!
# Further two-site cases of the order rule

The source and second site may be cubic if the chosen incident edges
can be deleted together. In particular this works with the cut
hypotheses of Section 9 applied at those two vertices. No edge is
required between the sites. The reserved exit may be a protected pair.
-/
noncomputable section
namespace Gap.Source
open Finset Labelled Slots
open scoped Classical
variable {X V D : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    [Fintype D] {G H : SimpleGraph V} {p c a : V} {L : Exterior X V D} {d e f g : D}
    {C : Finset V}

omit [Fintype X] in
theorem TwoLaw.mono (h : TwoLaw H L p a d e) (hsub : H ≤ G) : TwoLaw G L p a d e := by
  apply Program.map h
  rintro I inst w B _ _ _ ⟨M,h₄,ht⟩
  refine ⟨M,?_,ht⟩
  intro i
  have hi := h₄ i
  exact ⟨hi.symm,fun u v he => hi.supp u v (mt (fun h => hsub h) he),hi.connected,
    hi.parity,hi.external,hi.saturation⟩

theorem two_reduced (hg : Subcubic G) (hc : L.Effective c)
    (hcp : c ≠ p) (hac : a ≠ c) (hap : a ≠ p) (ha : Exit L a d) (hp : Exit L p e)
    (h : Shore.Conditions G C c a) (hc' : Shore.Site G C c) (ha' : Shore.Site G C a) :
    TwoLaw G L p a d e := by
  obtain ⟨H,hsub,hb,hdc,hda⟩ := Shore.reduce hac.symm h hc' ha'
  have hd := Shore.down hg hsub
  exact (two_sites (Shore.nonseparable hb hd) hd hc hdc hda hcp hac hap ha hp).mono hsub

/-- Apply the strengthened kernel connectivity condition on cubic
vertices only. A degree-two source or second site need not be marked. -/
theorem two_thick (hg : Subcubic G) (hb : Shore.ConnectedOn G univ 2)
    (hc : L.Effective c) (hcp : c ≠ p) (hac : a ≠ c) (hap : a ≠ p)
    (ha : Exit L a d) (hp : Exit L p e)
    (hthick : ∀ S : Finset V, c ∉ S → a ∉ S →
      ∀ i ∈ S, (neigh G i).card = 3 → 3 ≤ Shore.d G S)
    (forks : ∀ i, (i = c ∨ i = a) → (neigh G i).card = 3 →
      ∃ j k, G.Adj i j ∧ G.Adj i k ∧ j ≠ k ∧
        (j = c ∨ j = a ∨ (neigh G j).card = 3) ∧
        (k = c ∨ k = a ∨ (neigh G k).card = 3)) :
    TwoLaw G L p a d e := by
  let C := univ.filter fun i => i = c ∨ i = a ∨ (neigh G i).card = 3
  have h : Shore.Conditions G C c a := by
    refine ⟨by simp [C],by simp [C],hb,?_⟩
    intro S h₁ h₂ i hi hS
    rcases (mem_filter.mp hi).2 with h|h|h
    · exact (h₁ (h ▸ hS)).elim
    · exact (h₂ (h ▸ hS)).elim
    exact hthick S h₁ h₂ i hS h
  have site (i : V) (hi : i = c ∨ i = a) : Shore.Site G C i := by
    have hip : i ≠ p := by grind
    have hl := hb {i} i (mem_univ _) (mem_singleton_self _) p (mem_univ _)
      (by simpa using hip.symm)
    have hu : (neigh G i).card ≤ 3 := hg i
    by_cases h₂ : Shore.d G {i} = 2
    · exact Or.inl h₂
    rw [Shore.singleton] at hl h₂
    have ht : (neigh G i).card = 3 := by omega
    obtain ⟨j,k,hj,hk,hjk,h₁,h₂⟩ := forks i hi ht
    exact Or.inr ⟨j,k,by rwa [Shore.singleton],hj,hk,hjk,
      mem_filter.mpr ⟨mem_univ _,h₁⟩,mem_filter.mpr ⟨mem_univ _,h₂⟩⟩
  exact two_reduced hg hc hcp hac hap ha hp h (site _ (.inl rfl)) (site _ (.inr rfl))

omit [Fintype X] in
theorem TwoLaw.protected_pair (h : TwoLaw G L p a d e) (hp : Protected L p e f g) :
    ∃ (I : Type) (_ : Fintype I) (w : I → ℝ) (B : I → D → Bool) (M : I → V → V → ℕ),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∀ j, (∑ i, if B i j then w i else 0) = 2/3) ∧
      (∀ i, TwoOutcome G L p a d (B i) (M i)) ∧
      (∀ i, 0 < (B i f).toNat + (B i g).toNat ∧
        ((B i f).toNat + (B i g).toNat) % 2 = (B i e).toNat) ∧
      ∑ i, w i * (length (M i) + ((B i f).toNat + (B i g).toNat : ℕ) + (B i d).toNat) ≤
        4 * (Fintype.card V : ℝ) / 3 := by
  obtain ⟨I,inst,w,B,h₁,h₂,h₃,M,h₄,ht⟩ := Program.run h
  have eq (i) : (B i f).toNat + (B i g).toNat = Circle.reserved (B i e) := by
    have hd : (inc L.a L.b hp.x).card = 3 := by
      rw [hp.triple,card_insert_of_notMem (by simp [hp.ef,hp.eg]),card_pair hp.fg]
    have hs := (h₄ i).saturation _ hp.other hd
    rw [chosen,hp.triple,card_filter,sum_insert (by simp [hp.ef,hp.eg]),
      sum_pair hp.fg] at hs
    cases h₁ : B i e <;> cases h₂ : B i f <;> cases h₃ : B i g <;>
      simp [h₁,h₂,h₃] at hs <;> decide
  refine ⟨I,inst,w,B,M,h₁,h₂,h₃,h₄,?_,?_⟩
  · intro i
    rw [eq]
    exact Circle.reserved_spec _
  simp_rw [eq]
  exact ht

end Gap.Source
