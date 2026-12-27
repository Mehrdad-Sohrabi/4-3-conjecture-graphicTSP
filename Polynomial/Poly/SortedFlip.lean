import Poly.OuterDirectScripts

/-! # Transport of bundles and parity laws across changes of orientation -/
namespace Poly.Layout.Physical
open Gap Gap.Labelled Gap.Accounts Gap.Circle.Stem Gap.Missing Finset
open scoped Classical

variable {V F : Type} [Fintype V] [DecidableEq V] [Fintype F] {a b A B : F → V}

def SameEdges (a b A B : F → V) :=
  ∀ e, (A e = a e ∧ B e = b e) ∨ (A e = b e ∧ B e = a e)

namespace SameEdges
variable (h : SameEdges a b A B)
include h

omit [Fintype F] [Fintype V] [DecidableEq V] in
lemma symm : SameEdges A B a b := by
  intro e
  specialize h e
  grind

omit [Fintype V] in
lemma at_site (v : V) : inc A B v = inc a b v := by
  ext e
  simp only [inc,mem_filter,mem_univ,true_and]
  specialize h e
  grind

omit [Fintype F] in
lemma robust (he : noBridge a b) : noBridge A B := by
  intro S e ha hb
  have hor : (a e ∈ S ∧ b e ∉ S) ∨ (a e ∉ S ∧ b e ∈ S) := by
    specialize h e
    grind
  rcases hor with ⟨hl,hr⟩|⟨hl,hr⟩
  · obtain ⟨d,hd,hc⟩ := he S e hl hr
    exact ⟨d,hd,by specialize h d;grind⟩
  obtain ⟨d,hd,hc⟩ := he Sᶜ e (mem_compl.mpr hl) (by simpa using hr)
  refine ⟨d,hd,?_⟩
  rw [mem_compl,mem_compl] at hc
  specialize h d
  grind

omit [Fintype V] [Fintype F] [DecidableEq V] in
lemma touch {v u : V} {e : F} (he : Touch a b v e u) : Touch A B v e u := by
  specialize h e
  unfold Touch at *
  grind

omit [Fintype V] in
lemma bundled [DecidableEq F] {P : V → Finset F} (hp : Bundle P a b) : Bundle P A B := by
  intro v hv
  obtain ⟨hm,e,f,i,j,he,hf,hi,hj,ho⟩ := hp v hv
  rw [h.at_site]
  refine ⟨hm,e,f,i,j,he,hf,h.touch hi,h.touch hj,?_⟩
  intro S hs
  apply ho
  intro d ha hb
  specialize hs d
  specialize h d
  grind

omit [Fintype V] in
lemma law {I : Type} [Fintype I] {p : I → ℝ} {Y : I → F → Bool} (hp : Law a b p Y) :
    Law A B p Y := by
  exact ⟨hp.pos,hp.prob,fun i v => by rw [h.at_site];exact hp.even i v,hp.marginal⟩

end SameEdges
end Poly.Layout.Physical
