import Poly.RedManyMenu
import Poly.CycleRunBody

namespace Poly.CycleRun
open GraphicTSP Poly.Weave Poly.Trim Poly.Layout Poly.Cut Finset
open Gap Gap.Contraction Gap.Slots Gap.Shore Poly.Unlock.Register
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record} {k : C.Piece}

theorem width_general (h : Recorded d C) (hc : ConnectedOn (Contraction.inside k) univ 2) (S : Finset ℕ) :
    (delta (cell d C k) S).card = Shore.d (Contraction.inside k) (scope (C:=C) k S) := by
  have hx : Gap.Feasible (Contraction.inside k) (fun i j => (m (Contraction.inside k) i j : ℝ)) := by
    refine ⟨fun i j => by simp [m,(Contraction.inside k).adj_comm i j],fun _ _ => Nat.cast_nonneg _,
      fun i j h => by simp [m,h],?_⟩
    rintro U ⟨i,hi⟩ hu
    obtain ⟨j,hj⟩ : ∃ j, j ∉ U := by by_contra! hh;exact hu (eq_univ_of_forall hh)
    have he := hc _ i (mem_univ _) hi j (mem_univ _) hj
    unfold Shore.d Gap.cut at he
    unfold Gap.cut
    simpa only [Nat.cast_sum,Nat.cast_ofNat] using (Nat.cast_le (α:=ℝ)).mpr he
  have hh := (rim h k).cross hx (scope (C:=C) k S)
  apply Nat.cast_injective (R:=ℝ)
  simp only [Shore.d,Gap.cut,Nat.cast_sum]
  rw [← show _ = ∑ i ∈ scope (C:=C) k S, ∑ j ∈ (scope (C:=C) k S)ᶜ,
      (m (Contraction.inside k) i j : ℝ) from hh,delta,card_filter,Nat.cast_sum]
  refine sum_congr rfl fun e _ => ?_
  have he := (rim h k).valid e
  simp only [m,he,ite_true,scope,mem_filter,mem_univ,true_and]
  change _ = if ((cell d C k).ends e).1 ∈ S ↔ ((cell d C k).ends e).2 ∈ S
    then 0 else (↑(1:ℕ) : ℝ)
  split_ifs <;> norm_num

theorem general_strong (h : Recorded d C) (hc : ConnectedOn (Contraction.inside k) univ 2) :
    Strong (cell d C k) 2 := by
  rintro S ⟨hs,⟨i,hi⟩,j,hj,hj'⟩
  let a := node (k:=k) h (List.mem_toFinset.mp (hs hi))
  let b := node (k:=k) h hj
  rw [width_general h hc]
  exact hc _ a (mem_univ _) (mem_filter.mpr ⟨mem_univ _,hi⟩) b (mem_univ _)
    (fun h => hj' (mem_filter.mp h).2)

theorem general_degree (h : Recorded d C) (hc : ConnectedOn (Contraction.inside k) univ 2) :
    ∀ x, ∀ hx : x ∈ (cell d C k).verts, (cell d C k).deg x = (neigh (Contraction.inside k) (node h hx)).card := by
  intro x hx
  let a := node (k:=k) h hx
  have he : scope (C:=C) k {x} = {a} := by
    ext i
    simp only [scope,mem_filter,mem_singleton,mem_univ,true_and]
    exact ⟨fun hh => Subtype.ext (Fin.ext hh),fun hh => hh ▸ rfl⟩
  rw [← delta_singleton (room_inside h k).wf,width_general h hc,he,Shore.singleton]


theorem untouched (H : MGraph) :
    ∃ s ∈ Physical.skips3 H, Physical.cut3 H s = H := by
  let m := H.edges.length
  have hm : m ∈ List.range (H.edges.length + 1) := List.mem_range.mpr (Nat.lt_succ_self _)
  refine ⟨(m,m,m),installed hm hm hm,?_⟩
  unfold Physical.cut3
  have he : H.edges.filter (fun e => let i := H.edges.idxOf e
                                    i != m && i != m && i != m) = H.edges := by
    apply List.filter_eq_self.mpr
    intro e h
    have hh : H.edges.idxOf e ≠ m := (List.idxOf_lt_length_of_mem h).ne
    simp [hh]
  rw [he]

end Poly.CycleRun
