import Gap.SourceSharedLaw

/-! Sample any finite family of compatible vertex expansions.
Expansion at one vertex preserves the old incidences and the outside
routes used by every remaining vertex. Applying the laws in reverse
order yields a common distribution on the original labels. -/
noncomputable section
namespace Gap.Source
open Finset Labelled Accounts
open scoped Classical
variable {X D Y F : Type} [Fintype X] [DecidableEq X] [Fintype D]
  {a b : D → X} {Q : X → Demand D} {T : Finset X}

def Mobile (a b : D → X) (x : X) (Q : Demand D) : Prop :=
  ∀ {Y F : Type} [Fintype Y] [DecidableEq Y] [Fintype F]
    (l r : F → Y) (y : Y) (j : D ↪ F), (∀ e, l e ≠ r e) → noBridge l r →
      Station a b x l r y j →
      Program l r y (fun I _ w C => Q I w (fun i => C i ∘ j))

theorem positive_parity (hl : ∀ e, a e ≠ b e) (hb : noBridge a b) :
    ∃ (I : Type) (_ : Fintype I) (w : I → ℝ) (B : I → D → Bool),
      (∀ i, 0 < w i) ∧ Law a b w B := by
  obtain ⟨I,f,w,B,hp,ht,hd,hm⟩ := parity a b hl hb
  let J := univ.filter fun i => 0 < w i
  have hJ (i : ↥J) : 0 < w i.val := (mem_filter.mp i.property).2
  have hsum (g : I → ℝ) (hz : ∀ i, w i = 0 → g i = 0) :
      ∑ i : ↥J, g i.val = ∑ i, g i := by
    rw [← sum_subtype J (p:=fun i => i ∈ J) (fun _ => Iff.rfl)]
    exact sum_subset (subset_univ _) fun i _ h =>
      hz i (le_antisymm (not_lt.mp fun hh => h (mem_filter.mpr ⟨mem_univ _,hh⟩)) (hp i))
  refine ⟨↥J,inferInstance,fun i => w i.val,fun i => B i.val,hJ,
    fun i => (hJ i).le,(hsum w fun _ => id).trans ht,fun i x => (hd i.val x).1,?_⟩
  intro e
  exact (hsum (fun i => if B i e then w i else 0) (by intro i hi; simp [hi])).trans (hm e)

omit [Fintype D] [Fintype X] in
theorem Mobile.collect (hr : ∀ x ∈ T, Mobile a b x (Q x)) :
    ∀ {Y F : Type} [Fintype Y] [DecidableEq Y] [Fintype F] (l r : F → Y)
      (g : X ↪ Y) (j : D ↪ F), (∀ e, l e ≠ r e) → noBridge l r →
      (∀ x ∈ T, Station a b x l r (g x) j) →
      ∃ (I : Type) (_ : Fintype I) (w : I → ℝ) (C : I → F → Bool),
        (∀ i, 0 < w i) ∧ Law l r w C ∧ ∀ x ∈ T, Q x I w (fun i => C i ∘ j) := by
  induction T using Finset.induction_on with
  | empty =>
    intro Y F _ _ _ l r _ _ hl hb _
    obtain ⟨I,f,w,B,hp,hw⟩ := positive_parity hl hb
    exact ⟨I,f,w,B,hp,hw,by simp⟩
  | @insert x T hx ih =>
    intro Y F _ _ _ l r g j hl hb h
    obtain ⟨Z,E,u,v,k,A,B,i,f,h₁,h₂,h₃,h₄,h₅⟩ :=
      hr x (mem_insert_self _ _) l r (g x) j hl hb (h x (mem_insert_self _ _))
    obtain ⟨I,fi,w,C,hp,hw,hok⟩ := ih (fun y hy => hr _ (mem_insert_of_mem hy)) A B
      (g.trans f) (j.trans i) h₁ h₂ (fun y hy =>
        (h y (mem_insert_of_mem hy)).trans (h₃ _ (g.injective.ne (ne_of_mem_of_not_mem hy hx))))
    have valid (q) : Valid A B (C q) := fun t =>
      ⟨hw.even q t,hw.saturated q (hp q) t⟩
    refine ⟨I,fi,w,fun q => C q ∘ i,hp,
      ⟨hw.pos,hw.prob,fun q => h₄ _ (valid q),fun e => hw.marginal (i e)⟩,?_⟩
    intro y hy
    rcases mem_insert.mp hy with rfl|hy
    · exact h₅ I w C hw.pos hw.prob valid hw.marginal
    exact hok _ hy

theorem Mobile.joint (hl : ∀ e, a e ≠ b e) (hb : noBridge a b)
    (hr : ∀ x ∈ T, Mobile a b x (Q x)) :
    ∃ (I : Type) (_ : Fintype I) (w : I → ℝ) (C : I → D → Bool),
      (∀ i, 0 < w i) ∧ Law a b w C ∧ ∀ x ∈ T, Q x I w C :=
  collect hr a b (Function.Embedding.refl X) (Function.Embedding.refl D) hl hb
    (fun x _ => Station.refl a b x)

end Gap.Source
