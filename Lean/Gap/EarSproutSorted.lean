import Gap.EarSproutStage

/-! # Composition of trunk steps and ordinary ear steps -/
noncomputable section
namespace Gap.Ear.Sprout
open Finset Links Separation Labelled
open scoped Classical
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] {L : Ends V E}
  {K T H U D : Finset V} {side : E → Bool} {F J B : Finset E}
  {R : Rims L} {old new : Requests V E} {q : ↥D} {A : V → Prop}
  {Q : V → E → Prop} {M : SimpleGraph V} {f : V → V}

inductive Sorted (Q : V → E → Prop) (M : SimpleGraph V) (A : V → Prop) (R : Rims L) (F : Finset E)
    (K : Finset V) (side : E → Bool) (r : V → ℕ) : Finset V → Finset E → Prop
  | ear {U : Finset V} {B : Finset E}
      (h : Ranked R F K side r U B) (ha : ∀ i ∈ U, ¬ A i) : Sorted Q M A R F K side r U B
  | tree {D : Finset V} {u : V} {W J : Type} [Fintype W] [Fintype J]
      {U : Finset V} {B : Finset E} {f : V → V}
      {P : Layer.Plan L K D side A M u} (Y : Layer.Frame P W J) (hD : Block L K D f)
      (ha : ∀ x ∈ K, Adequate (R x)) (hZ : Extra Y R Q U B r)
      (hc : Closed Y R Q B r) : Sorted Q M A R F K side r U B

lemma prepare (hl : ∀ e, L.a e ≠ L.b e)
    (hk : Private (graph L) Tᶜ K) (hs : Stage L K U B old new)
    (he : Step R K U B old new) (ha : ∀ i ∈ U, ¬ A i)
    (hp : Prior L T F) (h : Run L (T \ U) new J) (hb : B ⊆ F) (hj : J ⊆ F) :
    ∃ g : V → ℕ, ∀ r : V → ℕ, (∀ i ∈ U, ∀ j ∈ U, (r i < r j ↔ g i < g j)) →
      (∀ i ∈ U, ∀ j ∉ T, r j < r i) → Sorted Q M A R F K (old K) r U B := by
    have price : Priced R F K (old K) U B := by
      cases he.choice with
      | one C hsingle =>
        obtain ⟨hn,ha⟩ := hsingle
        have ht := C.active hk hp hb _ hn
        refine .one C ⟨hn,ht.1,ht.2,?_⟩
        rcases ha with hc|hc|⟨H,hh,_,t,h₁,h₂,ht⟩
        · exact .inl hc
        · exact .inr (.inl hc)
        exact .inr (.inr ⟨t,h₁,h₂,extra_effective _ hh.attached
          (Run.private_route C hk.sub_compl h hh) hj ht⟩)
      | two C ht => exact .two C ht
      | @three q B he ht hf =>
        subst K
        exact .three rfl ht hf (spokes_active hk hp _ hf hs.within hb hl)
    obtain ⟨g,hg⟩ := price.local_rank
    refine ⟨g,?_⟩
    intro r hs' he'
    refine .ear (hg r hs' ?_) ha
    exact fun i hi j hj hadj =>
      he' _ hi _ (mem_compl.mp ((hk.closed _ (hs.sub hi) _ hadj).resolve_right hj))

inductive Ordered (Q : V → E → Prop) (M : SimpleGraph V) (A : V → Prop) (R : Rims L) (F : Finset E) (r : V → ℕ) : Finset V → Requests V E → Finset E → Prop
  | done (old : Requests V E) : Ordered Q M A R F r ∅ old ∅
  | next {T K U : Finset V} {B J : Finset E} {old new : Requests V E}
      (component : Private (graph L) Tᶜ K)
      (first : Stage L K U B old new)
      (price : Sorted Q M A R F K (old K) r U B)
      (earlier : ∀ i ∈ U, ∀ j ∉ T, r j < r i)
      (disjoint : Disjoint B J)
      (rest : Ordered Q M A R F r (T \ U) new J) : Ordered Q M A R F r T old (B ∪ J)

variable {r : V → ℕ}

lemma Ordered.above (h : Ordered Q M A R F r T old J) :
    ∀ i ∈ T, ∀ j ∉ T, r j < r i := by
  induction h with
  | done => simp
  | @next T K U B J old new hk hs hp he hd rest ih =>
    intro i hi j hj
    by_cases hu : i ∈ U
    · exact he _ hu _ hj
    exact ih _ (mem_sdiff.mpr ⟨hi,hu⟩) _ (by simp [hj])

lemma Ordered.run (h : Ordered Q M A R F r T old J) : Run L T old J := by
  induction h with
  | done => exact .done _
  | next hk hs _ _ _ _ ih => exact .next hk hs ih

end Gap.Ear.Sprout
