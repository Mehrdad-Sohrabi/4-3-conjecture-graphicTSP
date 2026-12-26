import Gap.AdaptivePairPrice

/-!
# Recursion through arbitrary two-edge cuts

Every outcome still has a matching complement on the completed
kernel. The induction keeps the strict saving on either side.
-/
noncomputable section
namespace Gap.Adaptive.Policy
open Finset GraphicTSP GraphicTSP.Matching Obstruction Peripheral Flexible
open scoped Classical
variable {J : MGraph} {b : J.Edge} {U : Finset ℕ}

lemma order_of_strong (h : Strong J) : 3 ≤ J.verts.toFinset.card := by
  obtain ⟨A,hs,hn,_⟩ := h
  exact hn.trans (card_le_card hs)

theorem resolve (h : Valid b) : Feasible b (Strong J) := by
  generalize hn : J.verts.toFinset.card = n
  induction n using Nat.strong_induction_on generalizing J with
  | ind n ih =>
    by_cases hc : Cubic3 J
    · exact cubic hc b order_of_strong
    obtain ⟨U,m⟩ := choose h hc
    obtain ⟨L,rfl⟩ := side h.wf m.shore.1 m.shore.2.1
    have hb := L.recover h m
    have hr := (L.rev h.wf).valid h hb
    have ext := ih _ (lt_of_lt_of_eq (L.rev h.wf).smaller hn) hr rfl
    refine L.merge h.wf h hb (cubic (L.inner h m) L.link order_of_strong) ext ?_
    rintro ⟨A,ha⟩
    rcases L.side_core ha with hi|ho
    · exact Or.inl (L.core h ha hi)
    exact Or.inr ((L.rev h.wf).core h ha ho)

theorem robust (h : Valid b) (hs : Strong J) : Feasible b True := by
  obtain ⟨I,inst,p,B,D,hl,hr,hp,hs'⟩ := resolve h
  exact ⟨I,inst,p,B,D,hl,hr,hp,fun _ => hs' hs⟩

theorem minimal (h : Valid b) (m : Minimal b U) (hs : 3 ≤ U.card) : Feasible b True := by
  obtain ⟨L,rfl⟩ := side h.wf m.shore.1 m.shore.2.1
  have hb := L.recover h m
  have hr := (L.rev h.wf).valid h hb
  have hi : Feasible L.link True :=
    cubic (L.inner h m) L.link (fun _ => by rw [L.verts];exact hs)
  exact L.merge h.wf h hb hi (resolve hr) (fun _ => Or.inl trivial)

end Gap.Adaptive.Policy
