import Gap.SourceSliceCuts

/-! A two-attachment branch meeting opposite exits can be separated
at the source, then ordered after the complementary component. -/
noncomputable section
namespace Gap.Source

open Finset Slots Lines Shore
open scoped Classical
variable {X V D : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    [Fintype D] {G H : SimpleGraph V} {p c a x y : V} {C U Y S : Finset V}
    {L : Exterior X V D} {d e : D}

omit [Fintype V] [DecidableEq V] in
theorem Slice.bridge (hg : Interior G p a) (hi : ∀ i ∈ U, Inner p a i)
    (_hcu : c ∉ U) (_hxu : x ∈ U)
    (hc : ∀ i, Inner p a i → i ∉ U → ∀ j ∈ U, G.Adj i j → i = c ∧ j = x)
    (hsub : H ≤ G) (hcx : ¬ H.Adj c x)
    (he : ∀ i ∈ U, ∀ j ∈ U, G.Adj i j → H.Adj i j) :
    Slice H p a U := by
  refine ⟨hi,?_,?_⟩
  · intro j hj i hii hij
    by_contra hno
    obtain ⟨rfl,rfl⟩ := hc i hii hno j hj (hsub hij.symm)
    exact hcx hij.symm
  intro P hP i hi' j hj'
  let Q := fun i => if i ∈ U then P i else P x
  have edge (u v) (hu : Inner p a u) (hv : Inner p a v) (hadj : G.Adj u v) : Q u ↔ Q v := by
    by_cases hu' : u ∈ U <;> by_cases hv' : v ∈ U
    · simpa [Q,hu',hv'] using hP u hu' v hv' (he _ hu' _ hv' hadj)
    · have := (hc v hv hv' u hu' hadj.symm).2
      simp [Q,hv',this]
    · have := (hc u hu hu' v hv' hadj).2
      simp [Q,hu',this]
    simp [Q,hu',hv']
  simpa [Q,hi',hj'] using hg Q edge i j (hi _ hi') (hi _ hj')

theorem contacts (hpa : p ≠ a) :
    flow G Y {p,a} = (neigh G p ∩ Y).card + (neigh G a ∩ Y).card := by
  have aux (i) : neigh G i ∩ Y = Y.filter (G.Adj i) := by
    ext x
    simp [mem_neigh,and_comm]
  rw [swap,flow,sum_pair hpa,aux,aux,card_filter,card_filter]
  rfl

theorem Branch.sides (h : Branch G p a c x Y) (hg : Interior G p a) :
    ∃ U, (∀ i, i ∈ U ↔ Inner p a i ∧ i ∉ Y) ∧
      Slice (breakAt G c x) p a U ∧ Slice (breakAt G c x) p a Y := by
  let U := ({p,a} : Finset V)ᶜ ∩ Yᶜ
  have mem (i) : i ∈ U ↔ Inner p a i ∧ i ∉ Y := by simp [U,Inner,and_assoc]
  have hcu := (mem _).mpr ⟨h.start,h.incoming⟩
  have hxu : x ∉ U := fun he => ((mem x).mp he).2 h.outgoing
  have hcx : ¬ (breakAt G c x).Adj c x := fun he => he.2.1 ⟨rfl,rfl⟩
  refine ⟨U,mem,?_,?_⟩
  · apply Slice.bridge hg (fun i hi => ((mem i).mp hi).1) hxu hcu _
      (break_le _ _ _) (fun he => hcx he.symm)
    · intro i hi j hj he
      exact ⟨he,fun h => hxu (h.2 ▸ hj),fun h => hxu (h.1 ▸ hi)⟩
    intro i hi hno j hj he
    have hh : i ∈ Y := by by_contra hn; exact hno ((mem _).mpr ⟨hi,hn⟩)
    obtain ⟨hj,hj'⟩ := (mem _).mp hj
    exact (h.only j hj hj' i hh he.symm).symm
  apply Slice.bridge hg h.inside h.incoming h.outgoing h.only (break_le _ _ _) hcx
  exact fun i hi j hj he =>
    ⟨he,fun eq => h.incoming (eq.1 ▸ hi),fun eq => h.incoming (eq.2 ▸ hj)⟩

theorem TwoInput.opposite (h : TwoInput G p a C L.Effective)
    (hc : (neigh G c).card = 3) (he : L.Effective c) (ht : ¬ G.Adj p a)
    (ha : Exit L a d) (hp : Exit L p e) (hb : Branch G p a c x Y)
    (hy : (neigh G p ∩ Y).Nonempty) (hy' : (neigh G a ∩ Y).Nonempty) :
    TwoLaw G L p a d e ∧ TwoLaw G L a p e d := by
  obtain ⟨U,mem,hu,hyc⟩ := hb.sides h.inside
  have hd : Disjoint U Y := disjoint_left.mpr fun i hi => ((mem i).mp hi).2
  have hcnt := hb.attachments
  rw [contacts h.ne] at hcnt
  have hpy := card_pos.mpr hy
  have hay := card_pos.mpr hy'
  let H := breakAt G c x
  have facts (i : V) (hi : i = p ∨ i = a) (hct : (neigh G i ∩ Y).card = 1)
      (hlo : 2 ≤ (neigh G i).card) :
      (neigh H i ∩ Y).Nonempty ∧ (neigh H i ∩ U).Nonempty ∧ (neigh H i \ U).card = 1 := by
    have hin : ¬ Inner p a i := by unfold Inner; grind
    have hic : i ≠ c := fun e => hin (e.symm ▸ hb.start)
    have hix : i ≠ x := fun e => hin (e.symm ▸ hb.inside _ hb.outgoing)
    have hnb : neigh H i = neigh G i := by
      ext j
      simp [H,mem_neigh,breakAt,hic,hix]
    have hi' (j) (hj : G.Adj i j) : Inner p a j := by
      have := hj.ne
      have := hj.symm
      unfold Inner
      grind
    have eq : neigh G i \ U = neigh G i ∩ Y := by
      ext j
      simp only [mem_sdiff,mem_inter,mem,mem_neigh]
      have := hi' j
      tauto
    have := card_inter_add_card_sdiff (neigh G i) U
    rw [eq] at this
    rw [hnb,eq,hct]
    exact ⟨card_pos.mp (by omega),card_pos.mp (by omega),rfl⟩
  obtain ⟨h₁,h₂,h₃⟩ := facts p (.inl rfl) (by omega) (h.degree _ _ h.ne)
  obtain ⟨k₁,k₂,k₃⟩ := facts a (.inr rfl) (by omega) (h.degree _ _ h.ne.symm)
  have hh : ConnectedOn H univ 2 := hu.restore hyc hd h₂ k₂ h₁ k₁
    (Slice.after_cut h.base h.away hb.head hc (fun _ => hb.cubic))
  have hs : H ≤ G := break_le _ _ _
  have hsub := Shore.down h.cubic hs
  have hg := Shore.nonseparable hh hsub
  have hc' : (neigh H c).card = 2 := by
    rw [← Shore.singleton,ends hb.head (by rwa [Shore.singleton])]
  have hcu := (mem _).mpr ⟨hb.start,hb.incoming⟩
  exact ⟨(hu.network hg hsub h.ne hcu hc' k₃ he ha hp).mono hs,
    (hu.rev.network hg hsub h.ne.symm hcu hc' h₃ he hp ha).mono hs⟩

end Gap.Source
