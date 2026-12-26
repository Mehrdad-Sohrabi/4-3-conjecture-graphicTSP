import Gap.SourceProgramBatch

/-! Pulling local input data and loads across an expansion elsewhere. -/
noncomputable section
namespace Gap.Source
open Finset Labelled Circle.Stem
open scoped Classical
variable {X V D Y F : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype D] [Fintype F]
    {G : SimpleGraph V} {p q : V} {L : Exterior X V D} {d e : D}
    {A B : F → Y} {y : Y} {j : D ↪ F}

structure Relay (L : Exterior X V D) (A B : F → Y) (y : Y) (j : D ↪ F) : Prop where
  same : Station L.a L.b L.z A B y j
  loopless : ∀ d, A d ≠ B d
  safe : noBridge A B

namespace Relay
variable (h : Relay L A B y j)

def network (p : V) : Exterior Y V F where
  a := A
  b := B
  z := y
  site := fun d => if hd : ∃ e, j e = d then L.site (Classical.choose hd) else p
  loopless := h.loopless
  safe := h.safe

omit [Fintype X] [Fintype Y] [Fintype F] [Fintype V] [DecidableEq V] in
lemma site (p : V) (d : D) : (h.network p).site (j d) = L.site d := by
  have hd : ∃ e, j e = j d := ⟨d,rfl⟩
  simp only [network,dite_eq_left hd,j.injective (Classical.choose_spec hd)]

omit [Fintype X] [Fintype Y] [Fintype V] [DecidableEq V] in
lemma incident (p : V) (d : D) : j d ∈ inc (h.network p).a (h.network p).b y ↔
    d ∈ inc L.a L.b L.z := by
  rw [inc,inc,mem_filter,mem_filter]
  simp only [network,mem_univ,true_and,h.same.left,h.same.right]

omit [Fintype X] [Fintype Y] [Fintype V] [DecidableEq V] in
lemma exit (he : Exit L q e) : Exit (h.network p) q (j e) :=
  ⟨(h.incident p _).mpr he.incident,(h.site _ _).trans he.site⟩

omit [Fintype X] [Fintype Y] [Fintype F] [Fintype V] [DecidableEq V] in
lemma effective (he : L.Effective q) : (h.network p).Effective q := by
  obtain ⟨d,e,x,u,hd,he,h₁,h₂,h₃⟩ := he
  obtain ⟨x,u,h₁,h₂,h₃⟩ := h.same.route _ _ _ _ h₁ h₂ h₃
  exact ⟨j d,j e,x,u,(h.site _ _).trans hd,(h.site _ _).trans_ne he,h₁,h₂,h₃⟩

omit [Fintype X] [Fintype Y] [Fintype F] [Fintype V] [DecidableEq V] in
lemma linked (hl : L.Linked p q) : (h.network p).Linked p q := by
  obtain ⟨d,e,x,u,hd,he,h₁,h₂,h₃⟩ := hl
  obtain ⟨x,u,h₁,h₂,h₃⟩ := h.same.route _ _ _ _ h₁ h₂ h₃
  exact ⟨j d,j e,x,u,(h.site _ _).trans hd,(h.site _ _).trans he,h₁,h₂,h₃⟩

omit [Fintype X] [Fintype Y] [Fintype V] in
lemma load (C : F → Bool) (p v : V) :
    L.load (C ∘ j) v = (h.network p).load C v := by
  apply card_bij (fun e _ => j e)
  · intro d hd
    obtain ⟨hi,hv,he⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨(h.incident p _).mpr hi,(h.site _ _).trans hv,he⟩
  · exact fun _ _ _ _ hh => j.injective hh
  intro e he
  obtain ⟨hi,hv,he⟩ := mem_filter.mp he
  obtain ⟨d,rfl⟩ := h.same.cover _ (mem_filter.mp hi).2
  exact ⟨d,mem_filter.mpr ⟨(h.incident p _).mp hi,(h.site _ _).symm.trans hv,he⟩,rfl⟩

end Relay
end Gap.Source
