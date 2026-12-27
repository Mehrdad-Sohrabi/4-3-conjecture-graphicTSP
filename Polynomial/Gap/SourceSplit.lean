import Gap.SourceStation

/-!
# Simultaneous saturated pairs at distinct vertices

Split one pair at a time. Every other safety test survives: the two
copies of the current vertex stay joined by the new stem. On projecting
the law, the stem cancels in parity and the cubic copy forces use of
at least one edge of the prescribed pair.
-/
namespace Gap.Source
open Labelled Finset Circle.Stem
open scoped Classical
noncomputable section
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {a b : E → V} {v u : V} {P : E → Bool}

def liftPair (M : V → E → Bool) : Option V → Option E → Bool
  | some i,some e => M i e
  | _,_ => false

omit [Fintype E] in
theorem stays_safe {M : V → E → Bool} (hu : u ≠ v)
    (hs : Safe a b u (M u)) :
    Safe (start v P a) (stop v P b) (some u) (liftPair M (some u)) := by
  obtain ⟨e,f,i,j,he,hf,hie,hjf,hout⟩ := hs
  obtain ⟨x,y,hx,hy,ho⟩ := (Station.split a b P hu).route e f i j hie hjf hout
  exact ⟨some e,some f,x,y,he,hf,hx,hy,ho⟩

def chosen (a b : E → V) (B : E → Bool) (v : V) :=
  ((inc a b v).filter fun e => B e).card

def Good (a b : E → V) (T : Finset V) (M : V → E → Bool) (B : E → Bool) : Prop :=
  ∀ v, Even (chosen a b B v) ∧
    (v ∉ T → (inc a b v).card = 3 → chosen a b B v = 2) ∧
    (v ∈ T → ∃ e ∈ inc a b v, M v e = true ∧ B e = true)

omit [Fintype V] in
private theorem same_count (P : E → Bool) (hu : u ≠ v) :
    (inc (start v P a) (stop v P b) (some u)).card = (inc a b u).card := by
  simpa using elsewhere (a:=a) (b:=b) (P:=P) (fun _ => true) hu

omit [Fintype V] in
private theorem project_good {M : V → E → Bool} {T : Finset V} {B : Option E → Bool}
    (hv : v ∈ T) (hp : ((inc a b v).filter fun e => M v e).card = 2)
    (h : Good (start v (M v) a) (stop v (M v) b)
      ((T.erase v).image some) (liftPair M) B) :
    Good a b T M (fun e => B (some e)) := by
  intro u
  refine ⟨project B (fun i => (h i).1) u,?_,?_⟩
  · intro hu hdeg
    have hne : u ≠ v := fun hh => hu (hh.symm ▸ hv)
    have hsat := (h (some u)).2.1 (by simp [hu]) ((same_count _ hne).trans hdeg)
    exact (elsewhere B hne).symm.trans hsat
  intro hu
  by_cases he : u = v
  · subst u
    have hsat := (h none).2.1 (by simp) (by rw [child_deg,hp])
    unfold chosen at hsat
    rw [child_count] at hsat
    have hpos : 0 < ((inc a b v).filter fun e => M v e ∧ B (some e)).card := by
      cases hb : B none <;> simp [hb] at hsat <;> omega
    obtain ⟨e,he⟩ := card_pos.mp hpos
    exact ⟨e,(mem_filter.mp he).1,(mem_filter.mp he).2⟩
  obtain ⟨d,hd,hm,hb⟩ := (h (some u)).2.2 (by simp [hu,he])
  cases d with
  | none => contradiction
  | some e =>
    refine ⟨e,mem_filter.mpr ⟨mem_univ _,?_⟩,hm,hb⟩
    have hh := (mem_filter.mp hd).2
    simp only [start,stop,move] at hh
    split_ifs at hh <;> grind

/-- Conditions on each outcome of the global parity sampler. -/
def Valid (a b : E → V) (B : E → Bool) : Prop :=
  ∀ i, Even (chosen a b B i) ∧ ((inc a b i).card = 3 → chosen a b B i = 2)

/-- A fixed graph expansion. The old labels embed, so every prescribed
marginal survives under projection of any sampler on the expanded graph. -/
def Expansion (a b : E → V) (T : Finset V) (M : V → E → Bool) : Prop :=
  ∃ (X F : Type) (_ : Fintype X) (_ : DecidableEq X) (_ : Fintype F)
    (l r : F → X) (j : E ↪ F), (∀ d, l d ≠ r d) ∧ noBridge l r ∧
      ∀ B : F → Bool, Valid l r B → Good a b T M (B ∘ j)

def StableExpansion (a b : E → V) (T : Finset V) (M : V → E → Bool) : Prop :=
  ∃ (X F : Type) (_ : Fintype X) (_ : DecidableEq X) (_ : Fintype F)
    (l r : F → X) (j : E ↪ F) (g : V ↪ X), (∀ d, l d ≠ r d) ∧ noBridge l r ∧
      (∀ v ∉ T, Station a b v l r (g v) j) ∧
      ∀ B : F → Bool, Valid l r B → Good a b T M (B ∘ j)

theorem stable_by_count (n : ℕ) :
    ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] (a b : E → V)
      (T : Finset V) (M : V → E → Bool), T.card = n → (∀ e, a e ≠ b e) →
      noBridge a b → (∀ v ∈ T, Safe a b v (M v)) →
      (∀ v ∈ T, ((inc a b v).filter fun e => M v e).card = 2) →
      StableExpansion a b T M := by
  induction n with
  | zero =>
    intro V E _ _ _ a b T M hn hl hb hs hp
    refine ⟨V,E,inferInstance,inferInstance,inferInstance,a,b,Function.Embedding.refl E,
      Function.Embedding.refl V,hl,hb,fun v _ => Station.refl _ _ v,?_⟩
    intro B hB v
    exact ⟨(hB v).1,fun _ => (hB v).2,by simp [card_eq_zero.mp hn]⟩
  | succ n ih =>
    intro V E _ _ _ a b T M hn hl hb hs hp
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < T.card by omega)
    let A := start v (M v) a
    let D := stop v (M v) b
    let U := (T.erase v).image some
    have hc : U.card = n := by
      unfold U
      rw [card_image_of_injective _ (Option.some_injective _),
        card_erase_of_mem hv,hn]
      omega
    have hs' (x) (hx : x ∈ U) : Safe A D x (liftPair M x) := by
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
      exact stays_safe (mem_erase.mp hu).1 (hs u (mem_erase.mp hu).2)
    have hp' (x) (hx : x ∈ U) : ((inc A D x).filter fun e => liftPair M x e).card = 2 := by
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
      exact (elsewhere (liftPair M (some u)) (mem_erase.mp hu).1).trans (hp u (mem_erase.mp hu).2)
    obtain ⟨X,F,instX,decX,instF,l,r,j,g,h₁,h₂,hg,h₃⟩ := ih A D U (liftPair M) hc
      (split_loopless _ _ hl) (split_bridgeless hl hb (hs _ hv)) hs' hp'
    let k : E ↪ Option E := ⟨some,Option.some_injective _⟩
    let m : V ↪ Option V := ⟨some,Option.some_injective _⟩
    refine ⟨X,F,instX,decX,instF,l,r,k.trans j,m.trans g,h₁,h₂,?_,
      fun B hB => project_good hv (hp _ hv) (h₃ B hB)⟩
    intro x hx
    exact (Station.split a b (M v) (ne_of_mem_of_not_mem hv hx).symm).trans
      (hg (some x) (by simp [U,hx]))

theorem expand_pairs (T : Finset V) (M : V → E → Bool) (hl : ∀ e, a e ≠ b e)
    (hb : noBridge a b) (hs : ∀ v ∈ T, Safe a b v (M v))
    (hp : ∀ v ∈ T, ((inc a b v).filter fun e => M v e).card = 2) :
    Expansion a b T M :=
  by
    obtain ⟨X,F,instX,decX,instF,l,r,j,_,h₁,h₂,_,h₃⟩ :=
      stable_by_count _ a b T M rfl hl hb hs hp
    exact ⟨X,F,instX,decX,instF,l,r,j,h₁,h₂,h₃⟩

theorem split_pairs (T : Finset V) (M : V → E → Bool) (hl : ∀ e, a e ≠ b e)
    (hb : noBridge a b) (hs : ∀ v ∈ T, Safe a b v (M v))
    (hp : ∀ v ∈ T, ((inc a b v).filter fun e => M v e).card = 2) :
    ∃ (I : Type) (_ : Fintype I) (p : I → ℝ) (B : I → E → Bool),
      (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧
      (∀ i, Good a b T M (B i)) ∧ ∀ e, (∑ i, if B i e then p i else 0) = 2/3 := by
    obtain ⟨X,F,instX,decX,instF,l,r,j,h₁,h₂,h₃⟩ := expand_pairs T M hl hb hs hp
    obtain ⟨I,inst,p,B,hp,hs,hB,hm⟩ := parity l r h₁ h₂
    exact ⟨I,inst,p,fun i => B i ∘ j,hp,hs,fun i => h₃ _ (hB i),fun e => hm (j e)⟩

end
end Gap.Source
