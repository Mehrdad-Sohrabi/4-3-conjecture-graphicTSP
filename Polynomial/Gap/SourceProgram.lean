import Gap.SourceRealize

/-! A programmable vertex receives a connected expansion, then its
safe pairs are split. Sampling may be postponed until all vertices
have been expanded. The projected labels retain all old marginals. -/
noncomputable section
namespace Gap.Source
open Finset Sum Labelled Circle.Stem
open scoped Classical
variable {X V D E : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    [Fintype E] [Fintype D] {A B : E → V} {L : Exterior X V D} {a b : D → X} {z : X}

def Uniform (A B : E → V) := ∀ P : V → Prop, (∀ e, P (A e) ↔ P (B e)) → ∀ x y, P x ↔ P y

omit [Fintype E] [Fintype V] [DecidableEq V] in
theorem Uniform.reach 
    (hg : (Separation.graph (Links.Ends.mk A B)).Connected) : Uniform A B := by
  intro P he x y
  have hr := hg.preconnected x y
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  induction hr with
  | refl => rfl
  | @tail i j _ h ij =>
    apply ij.trans
    obtain ⟨_,e,hh⟩ := h
    rcases hh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact he _
    exact (he _).symm

omit [Fintype V] [Fintype D] [Fintype E] [DecidableEq V] in
theorem Exterior.preserve (L : Exterior X V D) (h : Uniform A B)
    {x : X} (hx : x ≠ L.z) :
    Station L.a L.b x (L.tail A) (L.head B) (inl x) inl := by
  refine ⟨?_,?_,?_,?_⟩
  · intro d; simp only [tail,Sum.elim_inl,attach];split_ifs <;> grind
  · intro d; simp only [head,Sum.elim_inl,attach];split_ifs <;> grind
  · rintro (d|e) hh
    · exact ⟨d,rfl⟩
    simp [tail,head] at hh
  intro e f i j hie hjf hout
  let w (d : D) (u : X) : X ⊕ V := if u = L.z then inr (L.site d) else inl u
  have hm (d : D) (u : X) (h' : Touch L.a L.b x d u) :
      Touch (L.tail A) (L.head B) (inl x) (.inl d) (w d u) := by
    unfold Touch at h'
    simp only [Touch,tail,head,attach,w,Sum.elim_inl]
    split_ifs <;> grind
  refine ⟨_,_,hm _ _ hie,hm _ _ hjf,?_⟩
  intro S hS
  have hall : ∀ u v, (inr u : X ⊕ V) ∈ S ↔ inr v ∈ S :=
    h (fun v => inr v ∈ S) (fun g => hS (.inr g) (by simp [tail]) (by simp [head]))
  let T := univ.filter fun u => w e u ∈ S
  have ht (d : D) (u : X) : w d u ∈ S ↔ u ∈ T := by
    simp only [T,mem_filter,mem_univ,true_and,w]
    split
    · exact hall _ _
    · rfl
  rw [ht,ht]
  apply hout
  intro d ha hb
  rw [← ht d,← ht d]
  apply hS (.inl d) <;> simp only [tail,head,Sum.elim_inl,attach] <;> split_ifs <;> grind

abbrev Demand (D : Type) := (I : Type) → [Fintype I] → (I → ℝ) → (I → D → Bool) → Prop

def Program (a b : D → X) (z : X) (Q : Demand D) : Prop :=
  ∃ (Y F : Type) (_ : Fintype Y) (_ : DecidableEq Y) (_ : Fintype F)
    (l r : F → Y) (j : D ↪ F) (g : X ↪ Y), (∀ d, l d ≠ r d) ∧ noBridge l r ∧
    (∀ x, x ≠ z → Station a b x l r (g x) j) ∧
    (∀ C : F → Bool, Valid l r C → ∀ x, Even (chosen a b (C ∘ j) x)) ∧
    ∀ (I : Type) [Fintype I] (w : I → ℝ) (C : I → F → Bool),
      (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 → (∀ i, Valid l r (C i)) →
      (∀ e, (∑ i, if C i e then w i else 0) = 2/3) → Q I w (fun i => C i ∘ j)

variable {Q R : Demand D}

omit [Fintype X] in
theorem Program.run (h : Program a b z Q) :
    ∃ (I : Type) (_ : Fintype I) (w : I → ℝ) (C : I → D → Bool),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∀ e, (∑ i, if C i e then w i else 0) = 2/3) ∧ Q I w C := by
  obtain ⟨Y,F,f,g,k,l,r,j,_,hl,hb,_,_,hp⟩ := h
  obtain ⟨I,fi,w,C,h₁,h₂,h₃,h₄⟩ := parity l r hl hb
  exact ⟨I,fi,w,fun i => C i ∘ j,h₁,h₂,fun e => h₄ (j e),hp I w C h₁ h₂ h₃ h₄⟩

omit [Fintype X] in
theorem Program.map (h : Program a b z Q)
    (f : ∀ (I : Type) [Fintype I] (w : I → ℝ) (C : I → D → Bool),
      (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
      (∀ e, (∑ i, if C i e then w i else 0) = 2/3) → Q I w C → R I w C) : Program a b z R := by
  obtain ⟨Y,F,g,u,k,l,r,j,m,hl,hb,ht,he,hp⟩ := h
  exact ⟨Y,F,g,u,k,l,r,j,m,hl,hb,ht,he,fun I _ w C h₁ h₂ h₃ h₄ =>
    f I w _ h₁ h₂ (fun e => h₄ (j e)) (hp I w C h₁ h₂ h₃ h₄)⟩

theorem Program.install (L : Exterior X V D) (A B : E → V) (h : Uniform A B)
    (T : Finset (X ⊕ V)) (M : X ⊕ V → D ⊕ E → Bool) (ht : ∀ x, inl x ∉ T)
    (hl : ∀ d, L.tail A d ≠ L.head B d) (hb : noBridge (L.tail A) (L.head B))
    (hs : ∀ v ∈ T, Safe (L.tail A) (L.head B) v (M v))
    (hp : ∀ v ∈ T, ((inc (L.tail A) (L.head B) v).filter fun e => M v e).card = 2)
    (hf : ∀ (I : Type) [Fintype I] (w : I → ℝ) (C : I → D ⊕ E → Bool),
      (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 → (∀ i, Good (L.tail A) (L.head B) T M (C i)) →
      (∀ e, (∑ i, if C i e then w i else 0) = 2/3) → Q I w (fun i => C i ∘ inl)) :
    Program L.a L.b L.z Q := by
  obtain ⟨Y,F,g,u,k,l,r,j,m,h₁,h₂,h₃,h₄⟩ :=
    stable_by_count _ _ _ _ _ rfl hl hb hs hp
  let jd : D ↪ F := (⟨inl,Sum.inl_injective⟩ : D ↪ D ⊕ E).trans j
  let gx : X ↪ Y := (⟨inl,Sum.inl_injective⟩ : X ↪ X ⊕ V).trans m
  exact ⟨Y,F,g,u,k,l,r,jd,gx,h₁,h₂,fun x hx => (L.preserve h hx).trans (h₃ _ (ht x)),
    fun C hC => L.project A B (C ∘ j) (fun i => (h₄ C hC i).1),
    fun I _ w C hw hv hs hm => hf I w (fun i => C i ∘ j) hw hv
      (fun i => h₄ _ (hs i)) (fun e => hm (j e))⟩

end Gap.Source
