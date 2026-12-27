import Poly.DispatchHanging

/-! # Why a stored request earns a third port

Only sides of boundary labels are used by the route. This matters
because nonincident labels need not have physical port coordinates. -/
namespace Poly.Layout.Dispatch
open Trim Gap Gap.Contraction Gap.Links GraphicTSP Finset Gap.Ear Gap.Circle.Stem
open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {V E : Type} [DecidableEq V] {L : Ends V E}
    {K D H : Finset V} {F J : Finset E} {side : E → Bool}

def Isolation (K D : Finset V) (j : V) (R : Rim L j) (p a : Fin R.n) (new : Requests V E) :=
  ∃ H, hanging L K D j H ∧ Request L H (new H) ∧
    ∃ t, t ≠ p ∧ t ≠ a ∧ ∀ e, Ear.boundary L H e → (new H e = true ↔ R.port e = t)


omit [DecidableEq V] in
lemma boundary_effective {v : V} (B : Rim L v) (hh : Attached L v H) (hr : RouteOut L H side J)
    (hsub : J ⊆ F) {p : Fin B.n} (he : ∀ e, Ear.boundary L H e → (side e = true ↔ B.port e = p)) :
    Effective F B p := by
  obtain ⟨e,he',d,hd',ht,hf,i,hi,j,hj,u,hu,w,hw,hea,hda,hc⟩ := hr
  have h₁ := he e ⟨_,hi,_,hu,hea⟩
  have h₂ := he d ⟨_,hj,_,hw,hda⟩
  have hn : B.port e ≠ B.port d := fun h => Bool.false_ne_true
    (hf.symm.trans (h₂.mpr (h.symm.trans (h₁.mp ht))))
  obtain rfl := hh.2.2 _ hi _ hu ⟨ne_of_mem_of_not_mem hi hu,e,hea⟩
  obtain rfl := hh.2.2 _ hj _ hw ⟨ne_of_mem_of_not_mem hj hw,d,hda⟩
  rw [← h₁.mp ht]
  refine (effective_pair B (hsub he') (hsub hd') hea.symm hda.symm hn ?_).1
  exact fun c h => hc c (fun a ha h₁ h₂ => h _ (hsub ha)
    (ne_of_mem_of_not_mem h₁ hh.2.1) (ne_of_mem_of_not_mem h₂ hh.2.1))

theorem effective [Fintype V] {T : Finset V} {q : ↥D} {old new : Requests V E}
    (A : Course L K D (old K) q) (ht : K ⊆ T)
    (h : Sprout.Run L (T \ A.used) new J) (hj : J ⊆ F)
    {R : Rim L q.val} {p a : Fin R.n} (hi : Isolation K D q.val R p a new) :
    ∃ t, t ≠ p ∧ t ≠ a ∧ Effective F R t := by
  obtain ⟨H,hh,_,t,h₁,h₂,he⟩ := hi
  exact ⟨t,h₁,h₂,boundary_effective R hh.attached
    (Sprout.Run.private_route A ht h hh) hj he⟩

end Poly.Layout.Dispatch
