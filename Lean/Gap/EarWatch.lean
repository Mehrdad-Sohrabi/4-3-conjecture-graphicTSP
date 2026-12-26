import Gap.EarBudget

/-! # Prescribing later routes at plain centers

For each plain center, split the boundary of every residual component
in the same branch into the labels at the center and the remaining
labels. Keep each nontrivial request. The ordinary-center prescriptions
for private components are left unchanged.
-/
noncomputable section
namespace Gap.Ear
open Finset Links Separation Labelled
open scoped Classical
variable {V E : Type} [DecidableEq V] {L : Ends V E}
  {K T H U D : Finset V} {q : ↥D} {B J : Finset E}
  {P : V → Prop} {R : Rims L} {old new : Requests V E}

def atCenter (L : Ends V E) (x : V) (e : E) : Bool :=
  decide (L.a e = x ∨ L.b e = x)

def Watching (L : Ends V E) (x : V) (K : Finset V) (new : Requests V E) :=
  ∀ H ⊆ K, Request L H (atCenter L x) → new H = atCenter L x

lemma watch (L : Ends V E) (K : Finset V) (x : V) (old : Requests V E) :
    ∃ new, Updates L K old new ∧ Watching L x K new := by
  let g (H : Finset V) := if H ⊆ K ∧ Request L H (atCenter L x) then atCenter L x else old H
  refine ⟨g,?_,fun H hh hr => ite_eq_left ⟨hh,hr⟩⟩
  intro H
  unfold g
  split
  · exact .inr (by assumption)
  exact .inl rfl

variable [Fintype E]
inductive Watched (P : V → Prop) (R : Rims L) (K : Finset V) (old new : Requests V E) :
    Finset V → Finset E → Prop
  | one {D : Finset V} {q : ↥D} (C : Course L K D (old K) q) (hs : Single C (R q.val) new)
      (hp : P q.val → Watching L q.val K new) : Watched P R K old new C.used C.labels
  | two {D : Finset V} {q : ↥D} (C : Course L K D (old K) q) (ht : Twin C R) :
      Watched P R K old new C.used C.labels
  | three {q : V} {B : Finset E} (he : K = {q}) (ht : Three (R q)) (hf : Spokes L q (R q) B) :
      Watched P R K old new K B

lemma Step.watching (h : Step R K U B old new) (hp : ∀ x, P x → R x = free L x) :
    ∃ f, Step R K U B old f ∧ Watched P R K old f U B := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := h
  cases h₇ with
  | @one D q C hs =>
    by_cases hh : P q.val
    · obtain ⟨f,hf,hw⟩ := watch L K q.val old
      have hs' : Single C (R q.val) f := by
        refine ⟨hs.1,.inr (.inl ?_)⟩
        rw [hp _ hh]
        exact trivial
      exact ⟨f,⟨h₁,h₂,h₃,h₄,h₅,hf,.one C hs'⟩,.one C hs' (fun _ => hw)⟩
    exact ⟨new,⟨h₁,h₂,h₃,h₄,h₅,h₆,.one C hs⟩,.one C hs (fun ht => (hh ht).elim)⟩
  | two C ht => exact ⟨new,⟨h₁,h₂,h₃,h₄,h₅,h₆,.two C ht⟩,.two C ht⟩
  | three he ht hf => exact ⟨new,⟨h₁,h₂,h₃,h₄,h₅,h₆,.three he ht hf⟩,.three he ht hf⟩

variable [Fintype V]
inductive Following (P : V → Prop) (R : Rims L) : Finset V → Requests V E → Finset E → Prop
  | done (old : Requests V E) : Following P R ∅ old ∅
  | next {T K U : Finset V} {B J : Finset E} {old new : Requests V E}
      (component : Private (graph L) Tᶜ K)
      (first : Step R K U B old new)
      (watched : Watched P R K old new U B)
      (rest : Following P R (T \ U) new J) : Following P R T old (B ∪ J)

lemma Following.trace (h : Following P R T old B) : Trace R T old B := by
  induction h with
  | done => exact .done _
  | next hk hs _ _ ih => exact .next hk hs ih

theorem follow (hl : ∀ e, L.a e ≠ L.b e) (hr : Valid L T old)
    (hR : ∀ x ∈ T, Adequate (R x)) (hp : ∀ x, P x → R x = free L x) :
    ∃ F, Following P R T old F := by
  induction T using Finset.strongInductionOn generalizing old with
  | _ T ih =>
    rcases eq_empty_or_nonempty T with h|⟨i,hi⟩
    · subst T
      exact ⟨_,.done _⟩
    obtain ⟨K,hi',hk⟩ := component (A:=Tᶜ) (x:=i) (by simp [hi]) (graph L)
    obtain ⟨U,F,new,hs⟩ := step hl hk.conn (hr _ hk.sub_compl ⟨i,hi'⟩)
      (fun _ h => hR _ (hk.sub_compl h))
    obtain ⟨f,hs,hw⟩ := hs.watching hp
    have hlt : T \ U ⊂ T := by
      obtain ⟨u,hu⟩ := hs.progress
      exact ⟨sdiff_subset,fun h => (mem_sdiff.mp (h (hk.sub_compl (hs.sub hu)))).2 hu⟩
    have hv : Valid L (T \ U) f := by
      intro H hh hn
      rcases hs.updates H with he|hh'
      · rw [← he]
        exact hr _ (hh.trans sdiff_subset) hn
      exact hh'.2
    obtain ⟨J,hJ⟩ := ih _ hlt hv (fun _ h => hR _ (mem_sdiff.mp h).1)
    exact ⟨_,.next hk hs hw hJ⟩

end Gap.Ear
