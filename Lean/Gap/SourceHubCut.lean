import Gap.SourceHub

/-! Counting true and added incidences in a hub completion. -/
noncomputable section
namespace Gap.Source.Chains
open Finset Labelled GraphicTSP Adaptive Slots Shore Adaptive.Obstruction GraphicTSP.Matching
open scoped Classical
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {G : SimpleGraph V} {K : V → Prop}
variable (P : Chains G K E) (T : Fin 3 → Node K)

def backSet (K : V → Prop) (U : Finset ℕ) : List ℕ :=
  ((univ.filter (fun i : Node K => named i ∈ U)).image Pack.key).toList

omit [DecidableEq V] in
theorem mem_back (i : Node K) (U : Finset ℕ) : Pack.key i ∈ backSet K U ↔ named i ∈ U := by
  simp [backSet,Pack.inj.eq_iff]

def pull (U : Finset ℕ) := P.lift (backSet K U)
theorem mem_pull (i : Node K) (U : Finset ℕ) : i.val ∈ P.pull U ↔ named i ∈ U :=
  (P.lift_node _ _).trans (mem_back _ _)

theorem degreeAt (i : Node K) :
    (P.hub T).graph.deg (named i) =
      (∑ k, if T k = i then 1 else 0) + (neigh G i.val).card := by
  have h1 : (neigh G i.val).card =
      (∑ e : P.First, if P.src e = i ∨ P.dst e = i then 1 else 0) := by
    have h := (P.at_node i).ncard_eq
    have he : {e | P.src e = i ∨ P.dst e = i} =
        (↑(univ.filter (fun e => P.src e = i ∨ P.dst e = i)) : Set P.First) := by ext; simp
    rw [he,Set.ncard_coe_finset,Set.ncard_coe_finset,P.number,card_filter] at h
    exact h
  rw [MGraph.deg,card_filter,← (P.hub T).num.sum_comp,Fintype.sum_sum_type,h1]
  simp only [P.touching]
  congr 1
  apply sum_congr rfl
  intro k _
  simp only [named,Pack.incident]
  simp [hub]

theorem degreeHub : (P.hub T).graph.deg (center K) = 3 := by
  rw [MGraph.deg,card_filter,← (P.hub T).num.sum_comp,Fintype.sum_sum_type]
  simp only [center,Pack.incident]
  simp [hub]

theorem wfHub : (P.hub T).graph.WF := by
  apply Pack.wf
  rintro (i|e)
  · intro h;cases h
  exact fun h => P.different _ (Option.some.inj h)

theorem transport (U : Finset ℕ) (ha : center K ∉ U) :
    (∑ k, if (T k).val ∈ P.pull U then 1 else 0) + d G (P.pull U)
      ≤ (boundary (P.hub T).graph U).card := by
  let s := T 0
  let t := T 1
  have h := P.transfer s t (backSet K U)
  have he : (univ.filter (Crosses (P.frame s t).graph (backSet K U))).erase (P.dummy s t) =
      univ.filter (fun f => f ≠ P.dummy s t ∧ Crosses (P.frame s t).graph (backSet K U) f) :=
    by ext; simp
  rw [he,card_filter,← (P.frame s t).num.sum_comp,Fintype.sum_option] at h
  simp only [dummy,ne_eq,Equiv.apply_eq_iff_eq,not_true_eq_false,false_and,ite_false,zero_add,
    reduceCtorEq,not_false_eq_true,true_and] at h
  rw [boundary,card_filter,← (P.hub T).num.sum_comp,Fintype.sum_sum_type]
  apply add_le_add
  · apply le_of_eq
    apply sum_congr rfl
    intro k _
    change _ = if Crosses _ _ (P.spoke T k) then 1 else 0
    simp [Crosses,P.spoke_ends,ha,P.mem_pull]
  apply le_trans h
  apply le_of_eq
  apply sum_congr rfl
  intro e _
  simp only [Crosses,Pack.ends,mem_toList]
  change (if Pack.key (P.src e) ∈ backSet K U ↔ Pack.key (P.dst e) ∉ backSet K U then 1 else 0) =
    if named (P.src e) ∈ U ↔ named (P.dst e) ∉ U then 1 else 0
  simp only [mem_back]

end Gap.Source.Chains
