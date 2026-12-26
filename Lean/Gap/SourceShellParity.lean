import Gap.SourceShellGates
import Gap.SourceWiring

/-! Reinsert the parity of each physical multiplicity in the original
wiring. Only exterior labels retain their original marginal requirement. -/
noncomputable section
namespace Gap.Source.Shell
open Finset Slots Labelled Accounts Missing Circle.Stem
open scoped Classical
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {a b : E → V} {S : Finset V} {p : ↥S} (h : Shell a b S)
    {C : Edge a b S → Bool} {B : E → Bool}

def put (C : Edge a b S → Bool) (m : ↥S → ↥S → ℕ) (e : E) :=
  if he : a e ∈ S ∧ b e ∈ S then decide (Odd (m ⟨a e,he.1⟩ ⟨b e,he.2⟩)) else C ⟨e,he⟩

omit [Fintype E] [DecidableEq E] [Fintype V] in
lemma old (C : Edge a b S → Bool) (m : ↥S → ↥S → ℕ) (d : Edge a b S) :
    put C m d.val = C d := by simp [put,d.property]

omit [DecidableEq E] in
lemma external (he : ∀ d : Edge a b S, B d.val = C d) (v : V) (hv : v ∉ S) :
    chosen (h.graph p).a (h.graph p).b C (some v) = chosen a b B v := by
  apply card_bij (fun e _ => e.val)
  · intro d hd
    rw [mem_filter,inc,mem_filter,graph] at hd
    simp only [inc,mem_filter,mem_univ,true_and,he,pivot] at hd ⊢
    split_ifs at hd <;> grind
  · exact fun _ _ _ _ => Subtype.ext
  intro e hh
  simp only [inc,mem_filter,mem_univ,true_and] at hh
  have hn : ¬(a e ∈ S ∧ b e ∈ S) := by grind
  refine ⟨⟨e,hn⟩,?_,rfl⟩
  rw [mem_filter,inc,mem_filter,graph]
  simp only [mem_univ,true_and,← he,pivot]
  split_ifs <;> grind

omit [DecidableEq E] in
lemma site_count (he : ∀ d : Edge a b S, B d.val = C d) (v : ↥S) :
    (h.graph p).load C v =
      ((inc a b v.val).filter fun e => ¬(a e ∈ S ∧ b e ∈ S) ∧ B e).card := by
  apply card_bij (fun e _ => e.val)
  · intro d hd
    have hn := d.property
    rw [mem_filter,inc,mem_filter,graph] at hd
    simp only [inc,mem_filter,mem_univ,true_and,he,site,Subtype.ext_iff,pivot] at hd ⊢
    split_ifs at hd <;> grind
  · exact fun _ _ _ _ => Subtype.ext
  intro e hh
  simp only [inc,mem_filter,mem_univ,true_and] at hh
  have hv := v.property
  refine ⟨⟨e,hh.2.1⟩,?_,rfl⟩
  rw [mem_filter,inc,mem_filter,graph]
  simp only [mem_univ,true_and,← he,site,Subtype.ext_iff,pivot]
  split_ifs <;> grind

omit [DecidableEq E] in
lemma inside (he : ∀ d : Edge a b S, B d.val = C d) (v : ↥S) :
    chosen a b B v.val = marks a b S B v.val + (h.graph p).load C v := by
  rw [h.site_count he]
  simp only [chosen,marks,Missing.inner,card_filter,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  split_ifs <;> grind

end Gap.Source.Shell

namespace Gap.Ear.Wiring
open Finset Slots Labelled Accounts Missing Contraction Source Source.Shell
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {M G : SimpleGraph V}
    (X : Wiring M G) {k : Member M}

omit [DecidableEq V] in
theorem shell (k : Member M) : Shell X.a X.b (fiber k) := ⟨fun e => (X.physical e).ne,X.expanded⟩

lemma put_marks (C : Shell.Edge X.a X.b (fiber k) → Bool)
    (m : ↥(fiber k) → ↥(fiber k) → ℕ)
    (hs : ∀ i j, m i j = m j i) (hg : ∀ i j, ¬ (inside k).Adj i j → m i j = 0)
    (v : ↥(fiber k)) :
    marks X.a X.b (fiber k) (put C m) v.val =
      (univ.filter fun w => Odd (m v w)).card := by
  let f (e : X.Wire) := if X.a e = v.val then X.b e else X.a e
  let T := (Missing.inner X.a X.b (fiber k) v.val).filter fun e => put C m e
  have ends (e) (he : e ∈ T) :
      (X.a e = v.val ∧ X.b e = f e) ∨ (X.a e = f e ∧ X.b e = v.val) := by
    have hi := (mem_filter.mp (mem_filter.mp (mem_filter.mp he).1).1).2
    unfold f
    split <;> tauto
  have hf (e) (he : e ∈ T) : f e ∈ fiber k := by
    have hh := (mem_filter.mp (mem_filter.mp he).1).2
    unfold f
    split <;> tauto
  apply card_bij (fun e he => (⟨f e,hf e he⟩ : ↥(fiber k)))
  · intro e he
    have hh := (mem_filter.mp (mem_filter.mp he).1).2
    have ht := (mem_filter.mp he).2
    rw [put,dite_eq_left hh,decide_eq_true_eq] at ht
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rcases ends e he with ⟨ha,hb⟩|⟨ha,hb⟩
    · rw [← show (⟨X.a e,hh.1⟩ : ↥(fiber k)) = v from Subtype.ext ha,
        ← show (⟨X.b e,hh.2⟩ : ↥(fiber k)) = ⟨f e,hf e he⟩ from Subtype.ext hb]
      exact ht
    rw [hs,← show (⟨X.b e,hh.2⟩ : ↥(fiber k)) = v from Subtype.ext hb,
      ← show (⟨X.a e,hh.1⟩ : ↥(fiber k)) = ⟨f e,hf e he⟩ from Subtype.ext ha]
    exact ht
  · intro e he d hd heq
    have h₁ := (mem_filter.mp (mem_filter.mp he).1).2
    have h₂ := (mem_filter.mp (mem_filter.mp hd).1).2
    apply X.unique_inner k h₁.1 h₁.2 h₂.1 h₂.2
    have h₃ := ends e he
    have h₄ := ends d hd
    have heq' : f e = f d := congrArg Subtype.val heq
    grind
  intro w hw
  have ho := (mem_filter.mp hw).2
  have ha : (inside k).Adj v w := by
    by_contra hn
    simp [hg v w hn] at ho
  obtain ⟨e,he⟩ := X.kept (inside_edge.mp ha)
  change (X.a e = v.val ∧ X.b e = w.val) ∨ (X.a e = w.val ∧ X.b e = v.val) at he
  have hv := v.property
  have hw' := w.property
  have hn := (inside_edge.mp ha).ne
  have hm : X.a e ∈ fiber k ∧ X.b e ∈ fiber k := by grind
  refine ⟨e,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by grind⟩,hm⟩,?_⟩,?_⟩
  · rw [put,dite_eq_left hm,decide_eq_true_eq]
    rcases he with ⟨he,hf⟩|⟨he,hf⟩
    · rwa [show (⟨X.a e,hm.1⟩ : ↥(fiber k)) = v from Subtype.ext he,
        show (⟨X.b e,hm.2⟩ : ↥(fiber k)) = w from Subtype.ext hf]
    rwa [show (⟨X.a e,hm.1⟩ : ↥(fiber k)) = w from Subtype.ext he,
      show (⟨X.b e,hm.2⟩ : ↥(fiber k)) = v from Subtype.ext hf,hs]
  apply Subtype.ext
  change f e = w.val
  unfold f
  split <;> grind

end Gap.Ear.Wiring
