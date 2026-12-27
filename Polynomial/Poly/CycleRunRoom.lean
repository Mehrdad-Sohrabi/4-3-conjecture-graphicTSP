import Poly.MarkAdjacent
import Poly.WeaveActualInterior

/-! # The installed station graph is a bridgeless labelled cycle -/
namespace Poly.CycleRun
open GraphicTSP Poly.Weave Poly.Trim Poly.Layout Poly.Cut Finset
open Gap Gap.Contraction Gap.Slots Gap.Shore Poly.Unlock.Register
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record} {k : C.Piece}

noncomputable abbrev cell (d : Record) (C : Cover G) (k : C.Piece) := room (graphInput G,d) (name d C k)
def node (h : Recorded d C) {x : ℕ} (hx : x ∈ (cell d C k).verts) : ↥(fiber k) :=
  ⟨⟨x,(room_inside h k).bound x hx⟩,(room_inside h k).contains _ hx⟩

noncomputable def rim (h : Recorded d C) (k : C.Piece) : Edges (Contraction.inside k) (cell d C k).Edge where
  a e := node h ((room_inside h k).wf.fst_mem e)
  b e := node h ((room_inside h k).wf.snd_mem e)
  valid e := ((in_room h k ((room_inside h k).a e) ((room_inside h k).b e)).mp
    ((cell d C k).edges.get_mem e)).2.2.2
  unique e f eq := by
    let z := room_inside h k
    let x : ↥(fiber k) := ⟨z.a e,z.mem_a e⟩
    let y : ↥(fiber k) := ⟨z.b e,z.mem_b e⟩
    have hh := ((in_room h k x.val y.val).mp ((cell d C k).edges.get_mem e)).2.2.2
    apply (room_full h k x y hh).unique
    · exact .inl ⟨rfl,rfl⟩
    rcases eq with ⟨a,b⟩|⟨a,b⟩
    · exact .inl ⟨congrArg Subtype.val a,congrArg Subtype.val b⟩
    exact .inr ⟨congrArg Subtype.val b,congrArg Subtype.val a⟩
  full i j ha := by
    obtain ⟨e,he,_⟩ := room_full h k i j ha
    refine ⟨e,?_⟩
    rcases he with ⟨a,b⟩|⟨a,b⟩
    · exact .inl ⟨Subtype.ext a.symm,Subtype.ext b.symm⟩
    exact .inr ⟨Subtype.ext a.symm,Subtype.ext b.symm⟩

noncomputable def scope (k : C.Piece) (S : Finset ℕ) := univ.filter (fun x : ↥(fiber k) => x.val.val ∈ S)

theorem width (h : Recorded d C) (ho : C.Ordinary k) (S : Finset ℕ) :
    (delta (cell d C k) S).card = Shore.d (Contraction.inside k) (scope (C:=C) k S) := by
  obtain ⟨a⟩ : Nonempty ↥(fiber k) := Fintype.card_pos_iff.mp (by
      rw [Fintype.card_coe];have := C.ordinary_size ho;omega)
  have hc := Physical.ThinPair.bridgeless (C:=C) (k:=k) (a:=a) (b:=a) (.inl (Mandate.ordinary_degree ho _))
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

end Poly.CycleRun
