import Gap.SourceDualLaw

/-! The two deletion rules for an effective source in a connected interior. -/
noncomputable section
namespace Gap.Source
open Finset Slots Lines Shore
open scoped Classical
variable {X V D : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    [Fintype D] {G H : SimpleGraph V} {p c a x : V} {C : Finset V}
    {L : Exterior X V D} {d e : D}

structure TwoInput (G : SimpleGraph V) (p a : V) (C : Finset V) (effective : V → Prop) :
    Prop where
  ne : p ≠ a
  base : ConnectedOn G univ 2
  cubic : Subcubic G
  inside : Interior G p a
  pair : ∀ i, (neigh G i).card = 3 →
    ∃ j ∈ C, ∃ k ∈ C, j ≠ k ∧ G.Adj i j ∧ G.Adj i k
  active : ∀ i ∈ C, (neigh G i).card = 2 → effective i
  away : ∀ S : Finset V, p ∉ S → a ∉ S →
    ∀ i ∈ S, (neigh G i).card = 3 → 3 ≤ Shore.d G S
  source : ∃ i, Inner p a i ∧ effective i

/-- The two deletions, on an inner neighbor and on a terminal. -/
def Available (G : SimpleGraph V) (p a c x : V) : Prop :=
  (Inner p a x ∧ (neigh G x).card = 3 ∧ Interior (breakAt G c x) p a) ∨
  (¬ Inner p a x ∧ ∃ y, Inner p a y ∧ y ≠ c ∧ G.Adj x y)

variable {effective : V → Prop}
namespace TwoInput
variable (h : TwoInput G p a C effective)
include h

theorem degree (i j : V) (hne : i ≠ j) : 2 ≤ (neigh G i).card := by
  rw [← Shore.singleton]
  exact h.base _ i (mem_univ _) (mem_singleton_self _) j (mem_univ _) (by simp [hne.symm])

theorem attached (i : V) (hi : i = p ∨ i = a) : ∃ x, Inner p a x ∧ G.Adj i x := by
  suffices aux : ∀ j, i ≠ j → (∀ x, x ≠ i → x ≠ j → Inner p a x) →
      ∃ x, Inner p a x ∧ G.Adj i x by
    have := h.ne
    rcases hi with rfl|rfl
    · exact aux a this (fun _ h₁ h₂ => ⟨h₁,h₂⟩)
    exact aux p this.symm (fun _ h₁ h₂ => ⟨h₂,h₁⟩)
  intro j hne ht
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp (h.degree i j hne)
  have he := mem_neigh.mp hx
  have hf := mem_neigh.mp hy
  by_cases hj : x = j
  · exact ⟨y,ht y hf.ne.symm (hj ▸ hxy.symm),hf⟩
  exact ⟨x,ht x he.ne.symm hj,he⟩

theorem region : Region G p a := by
  refine ⟨h.ne,h.cubic,h.inside,h.attached _ (.inl rfl),h.attached _ (.inr rfl),?_⟩
  rintro S ⟨i,hi⟩ hp _
  exact h.base S i (mem_univ _) hi p (mem_univ _) hp

theorem delete (hc : Inner p a c) (h₃ : (neigh G c).card = 3)
    (he : G.Adj c x) (hx : Available G p a c x) :
    Region (breakAt G c x) p a ∧ (neigh (breakAt G c x) c).card = 2 := by
  have aft (i : V) (hi : i = p ∨ i = a) :
      ∃ y, Inner p a y ∧ (breakAt G c x).Adj i y := by
    have hin : ¬ Inner p a i := by unfold Inner; grind
    have hic : i ≠ c := by grind
    by_cases hix : i = x
    · subst i
      obtain ⟨y,hy,hyc,he'⟩ := (hx.resolve_left (fun h => hin h.1)).2
      exact ⟨y,hy,he',by grind⟩
    obtain ⟨y,hy,he'⟩ := h.attached i hi
    exact ⟨y,hy,he',by grind⟩
  refine ⟨⟨h.ne,Shore.down h.cubic (break_le _ _ _),?_,aft _ (.inl rfl),
    aft _ (.inr rfl),?_⟩,?_⟩
  · rcases hx with ⟨_,_,hh⟩|⟨hx,_⟩
    · exact hh
    intro P hP
    exact h.inside P fun i j hi hj he => hP _ _ hi hj ⟨he,by grind⟩
  · intro S hs hp ha
    have hl := h.region.cuts _ hs hp ha
    have ht := break_eq he S
    split at ht
    · omega
    rename_i hn
    by_cases hcs : c ∈ S
    · have := h.away S hp ha c hcs h₃
      omega
    have hxs : x ∈ S := by tauto
    have hi : Inner p a x := ⟨ne_of_mem_of_not_mem hxs hp,ne_of_mem_of_not_mem hxs ha⟩
    have := h.away S hp ha x hxs (hx.resolve_right (fun h => h.1 hi)).2.1
    omega
  rw [← Shore.singleton,ends he (by rwa [Shore.singleton])]

theorem cubic_at (hn : ¬ ∃ i, Inner p a i ∧ effective i ∧ (neigh G i).card = 2)
    (hi : Inner p a x) (he : (neigh G x).card = 2 → effective x) :
    (neigh G x).card = 3 := by
  have hl := h.degree x p hi.1
  have hu : (neigh G x).card ≤ 3 := h.cubic x
  by_contra hh
  have h₂ : (neigh G x).card = 2 := by omega
  exact hn ⟨x,hi,he h₂,h₂⟩

end TwoInput

theorem TwoInput.rule (h : TwoInput G p a C L.Effective) (hc : Inner p a c)
    (he : L.Effective c) (h₃ : (neigh G c).card = 3) (hadj : G.Adj c x)
    (hx : Available G p a c x) (hl : L.Linked p a)
    (ha : Exit L a d) (hp : Exit L p e) : BothLaw G L p a d e := by
  obtain ⟨hg,h₂⟩ := h.delete hc h₃ hadj hx
  exact (hg.network hc he h₂ hl ha hp).mono (break_le _ _ _)

end Gap.Source
