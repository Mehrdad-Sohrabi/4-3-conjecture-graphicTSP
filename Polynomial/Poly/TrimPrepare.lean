import Gap.Construction

/-! Preparation with the three data fields specified. This is the
accounting argument of Gap.Change.prepare for an explicit change. -/
namespace Poly.Trim
open Gap Gap.Slots Gap.Change Finset
open scoped Classical
variable {V : Type} [Fintype V] {x z d : V → V → ℝ} {G : SimpleGraph V}

theorem prepare_data [DecidableEq V] (hz : HalfOptimal x z) (hn : Unsplit z)
    (hd : Change x (halves z) d) (hx : Feasible G x) :
    ∃ A : Prepared G x, A.U = ones (z+d) ∧ A.F = rest _ _ hd ∧
      A.P = univ.filter (fun i => deg d i = -1) ∧ A.budget = penalty z := by
  have ho : NoObstruction x z := fun _ _ _ => no_obstruction hz hn
  have host {i j : V} (h : 0 < z i j) : G.Adj i j :=
    by_contra fun h' => h.ne' (hz.support i j (hx.supp i j h'))
  have hr : Rings G (halves z) :=
    ⟨fun _ _ h => host (hz.frac_adj.mp h).1,hz.cycles hn,hz.rings_rigid hn⟩
  let P := univ.filter fun i => deg d i = -1
  let U := ones (z+d)
  let F := rest _ _ hd
  have hu : U ≤ G := by
    intro i j hij
    apply host
    rcases unit_cases hz hd hij with ⟨h,_⟩|⟨h,_⟩ <;> linarith
  have hsep (i j : V) (h : U.Adj i j) (hf : F.Adj i j) : False := by
    have h1 := (unit_iff hz hd i j).mp h
    linarith [hz.half_adj.mp hf.1,hf.2]
  have hpaid (i : V) (h : (neigh U i).card = 2) (hh : 3 ≤ deg x i) : i ∈ P := by
    have hv : neigh F i = ∅ := by
      apply eq_empty_of_forall_notMem
      intro j hj
      have ht := corner_cap hz hn hd (mem_neigh.mp hj)
      exact absurd h (by change (neigh U i).card ≤ 1 at ht; omega)
    have he := degree_formula hz hn hd i
    change deg z i + deg d i - 2 = ((neigh U i).card : ℝ) - capacity F i at he
    simp [h,capacity,hv] at he
    exact mem_filter.mpr ⟨mem_univ _, ((hd.degrees i).resolve_left
      (by have := hz.high i hh; linarith)).1⟩
  refine ⟨⟨F,U,P,hd.remaining hr,hu,hsep,safe hz hn hd ho,
    fun _ _ h => corner_cap hz hn hd h,no_unit_triangle hz hn hd,hpaid⟩,rfl,rfl,rfl,?_⟩
  change (P.card : ℝ) + ∑ i, |((neigh U i).card : ℝ) - capacity F i| = penalty z
  unfold P penalty
  rw [card_filter,Nat.cast_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have he := degree_formula hz hn hd i
  change deg z i + deg d i - 2 = ((neigh U i).card : ℝ) - capacity F i at he
  rw [← he]
  rcases hd.degrees i with h|⟨h,hi,_⟩
  · norm_num [h]
  · have h3 := hz.high i hi
    simp only [h,ite_true,Nat.cast_one,abs_of_nonneg (show 0 ≤ deg z i + -1 - 2 by linarith),
      abs_of_nonneg (show 0 ≤ deg z i - 2 by linarith)]
    ring

end Poly.Trim
