import Poly.RimSpec

/-! # A direct test for the one-rim branch
The second detour can be tested by reachability. Failure rules out
every disjoint induced rim at the other end of the distinguished edge.
This suffices for the single-rim saving in the ratio proof.
-/
namespace Poly.Rim
open GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Gap.Adaptive Gap.Adaptive.Peripheral

theorem can_start (G : MGraph) (c : ℕ) (d : List ℕ) :
    choices G c d ≠ [] ↔ ∃ a : G.Edge, G.Incident a c ∧ route G a.val d := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ h
    let e : G.Edge := ⟨i,List.mem_range.mp (List.mem_filter.mp hi).1⟩
    exact ⟨e,(mem_choices e).mp hi⟩
  rintro ⟨a,ha⟩ he
  have hi := (mem_choices a).mpr ha
  simp [he] at hi

theorem disjoint_test {G : MGraph} (h : Primitive G) (hs : SimpleStars G)
    (c : ℕ) (d : List ℕ) :
    choices G c d ≠ [] ↔
      ∃ T, Disjoint d.toFinset T ∧ c ∈ T ∧ InducedRim G T := by
  rw [can_start]
  constructor
  · rintro ⟨a,ha,hr⟩
    obtain ⟨y,he⟩ : ∃ y, Joins a c y := by
      rcases ha with h₁|h₂
      · exact ⟨(G.ends a).2,Or.inl (Prod.ext h₁ rfl)⟩
      · exact ⟨(G.ends a).1,Or.inr (Prod.ext rfl h₂)⟩
    obtain ⟨U,hd,hi,H,_⟩ := rim_of_route h hs he ((trial h.wf he d).mp hr)
    exact ⟨U,hd.symm,InducedRim.inside hi ha,H⟩
  rintro ⟨T,hd,hc,H⟩
  have hp : 0 < GraphicTSP.Matching.degIn G (· ∈ internalLabels G T) c := by rw [H c hc]; decide
  obtain ⟨a,ha,hi⟩ := InducedRim.positive hp
  obtain ⟨y,he⟩ : ∃ y, Joins a c y := by
    rcases hi with h₁|h₂
    · exact ⟨(G.ends a).2,Or.inl (Prod.ext h₁ rfl)⟩
    · exact ⟨(G.ends a).1,Or.inr (Prod.ext rfl h₂)⟩
  exact ⟨a,hi,(trial h.wf he d).mpr (route_of_rim h.wf H hd.symm he ha)⟩

theorem choices_time : ComputableInPolyTime (fun p : Input => choices p.1.1 p.1.2 p.2)
    encIn (encList encUnary) := by
  unfold choices encIn
  polytime

end Poly.Rim
