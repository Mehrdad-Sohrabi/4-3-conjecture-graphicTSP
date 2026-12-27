import Poly.PlainThird
import Poly.PlainTwin
import Poly.PlainMachine

/-! # Polynomial-time ordinary ear selection

Given a decoded layout with a prescribed split, `chosen` proves correctness
of the machine's first available job. It checks a single with a local payment
or a reserved edge, a double on two odd pieces, then a singleton triple.
Only the proof uses a circular order. On the graph, deleting the two
candidate contacts detects the local payment by component sizes.

`perform_spec` instantiates the theorem with the computed split, with
arbitrary request overrides. `machine` supplies its multi-tape complexity
bound on all input strings representing such data, including malformed
records. Neither the proof of the layout nor its circular order is required
as machine input.
-/
namespace Poly.Plain
open Poly.Layout Poly.Pathway Poly.Trim GraphicTSP GraphicTSP.Input Gap Gap.Contraction Gap.Ear Finset
open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
    {s t : List ℕ} {o x : C.Piece} {f : Frame} {hint : Layout.Pair}
variable {q : ↥(partSet d C f.2.1)} {a b : Layout.Edges d C f.1 f.2.1} {j : Job}


theorem chosen (h : Recorded d C) (hf : Dispatch.Framed hint d C o x s f)
    (ha : ∀ i ∈ partSet d C f.1, Adequate (C.mixed i)) :
    Answer hint d C f (choose (work G d f)) := by
  unfold choose
  split
  · rename_i he
    rw [Bool.not_eq_true',List.isEmpty_eq_false_iff] at he
    exact paid h hf (head_witness _ (List.length_pos_iff_exists_mem.mp (List.length_pos_iff.mpr he)))
  rename_i he
  have hs : single (work G d f) = [] := by simpa using he
  obtain ⟨hk,ht⟩ := missed h hf ha hs
  split
  · rename_i h'
    rw [Bool.not_eq_true',List.isEmpty_eq_false_iff] at h'
    exact twin_choice h hf ht (head_witness _
      (List.length_pos_iff_exists_mem.mp (List.length_pos_iff.mpr h')))
  rename_i h'
  have hm : twins (work G d f) = [] := by simpa using h'
  exact spoke_choice h hf hk ht (last_case h hf hk hm)
    (head_witness _ (distinct_exists h hf hk ha))

theorem perform_spec (h : Recorded d C) (hg : TwoConnected G)
    (hn : 3 ≤ Fintype.card (Fin n)) (hs : s ⊆ pieces d)
    (hx : name d C x ∈ s) (ho : name d C o ∉ s) :
    let p : State := ((graphInput G,d),name d C o,name d C x,s)
    Answer hint d C (Dispatch.stage hint p) (perform (hint,p)) := by
  intro p
  have hf := Dispatch.stage_spec (hint:=hint) h hg hn hs hx ho
  apply chosen h hf
  intro i hi
  apply C.mixed_adequate hg hn (r:=o)
  intro he
  subst i
  have hsub : parcel p ⊆ s := component_sub
  exact ho (hsub (in_decode.mp hi))

end Poly.Plain
