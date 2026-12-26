import Gap.EarRescue

/-! # Ordinary ears for the physical cover

No block, site, chord, or ear-choice hypothesis is needed here. The
cycle coordinates used in each price case are certified by actual
host edges. Every exterior label remembers both physical endpoints.
-/
noncomputable section
namespace Gap.Cover
open Finset Contraction Ear
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (C : Cover G) {A : C.Piece}

def ordinary_wheel (h : C.Ordinary A) : Wheel G A :=
  ⟨C.ordinary_size h,(Ear.order h).choose,(Ear.order h).choose_spec,h.2.2.1⟩

abbrev exterior := Ear.host C.packing G

def coordinates (A : C.Piece) : Rim C.exterior A :=
  if h : C.Ordinary A then (C.ordinary_wheel h).rim else ⟨4,le_rfl,fun _ => 0,fun _ _ => False⟩

lemma coordinates_ordinary (h : C.Ordinary A) :
    C.coordinates A = (C.ordinary_wheel h).rim := dite_eq_left h

theorem ordinary_ears (hg : TwoConnected G) (hn : 3 ≤ Fintype.card V)
    (T : Finset C.Piece) (ht : ∃ A, A ∉ T) (ho : ∀ A ∈ T, C.Ordinary A)
    (ask : Requests C.Piece (Edge C.packing G)) :
    ∃ old F, Trace C.coordinates T old F ∧ Solid C.exterior T T F ∧
    (∀ e ∈ F, left e ∈ T ∨ right e ∈ T) ∧
    ∀ K, Private (Separation.graph C.exterior) Tᶜ K →
      Request C.exterior K (ask K) → RouteOut C.exterior K (ask K) F := by
  refine Ear.ordinary (L:=C.exterior) (R:=C.coordinates) Contraction.loopless
    (host_access (hg.connected hn) ht) ?_ ask
  intro A hA
  rw [C.coordinates_ordinary (ho _ hA)]
  obtain ⟨B,hB⟩ := ht
  obtain ⟨z,rfl⟩ := Contraction.onto C.packing B
  exact (C.ordinary_wheel (ho _ hA)).adequate hg ⟨z,(ne_of_mem_of_not_mem hA hB).symm⟩

end Gap.Cover
