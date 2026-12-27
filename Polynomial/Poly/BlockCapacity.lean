import Poly.Blocks
import Gap.Connected

/-! LP objective and cut values on the actual input edge order. -/
namespace Poly
open GraphicTSP Finset
noncomputable section
open scoped Classical
namespace Edges
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {G : SimpleGraph V}
variable (L : Edges G E) {t : V → V → ℝ}
theorem real_degree (hs : ∀ i j, t i j = t j i) (ht : ∀ i j, ¬ G.Adj i j → t i j = 0) (i : V) :
    (∑ e, if L.a e = i ∨ L.b e = i then t (L.a e) (L.b e) else 0) = Gap.deg t i := by
  classical
  rw [← sum_filter]
  trans ∑ j ∈ univ.filter (G.Adj i), t i j
  · refine sum_bij (fun e _ => L.other i e) ?_ ?_ ?_ ?_
    · intro e he
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rcases L.ends (mem_filter.mp he).2 with ⟨h,k⟩|⟨h,k⟩
      · rw [← k, ← h]
        exact L.valid e
      · rw [← h, ← k]
        exact (L.valid e).symm
    · intro e he f hf heq
      apply L.unique
      have h := L.ends (mem_filter.mp he).2
      have k := L.ends (mem_filter.mp hf).2
      grind
    · intro j hj
      obtain ⟨e,h⟩ := L.full i j (mem_filter.mp hj).2
      refine ⟨e, mem_filter.mpr ⟨mem_univ _, by tauto⟩, ?_⟩
      have ne := (mem_filter.mp hj).2.ne
      unfold other
      grind
    · intro e he
      rcases L.ends (mem_filter.mp he).2 with ⟨h,k⟩|⟨h,k⟩
      · rw [h,k]
      · rw [k,h,hs]
  · exact sum_subset (filter_subset _ _) (fun j _ h => ht _ _
      (fun h' => h (mem_filter.mpr ⟨mem_univ _,h'⟩)))

theorem capacity (hs : ∀ i j, t i j = t j i) (ht : ∀ i j, ¬ G.Adj i j → t i j = 0) :
    (∑ e, t (L.a e) (L.b e)) = Gap.cost t := by
  have hh : (∑ i, Gap.deg t i) = 2 * ∑ e, t (L.a e) (L.b e) := by
    simp_rw [← L.real_degree hs ht]
    rw [sum_comm, mul_sum]
    apply sum_congr rfl
    intro e _
    have ne := (L.valid e).ne
    have h (i : V) : (if L.a e = i ∨ L.b e = i then t (L.a e) (L.b e) else 0) =
        (if L.a e = i then t (L.a e) (L.b e) else 0) + (if L.b e = i then t (L.a e) (L.b e) else 0) := by
      split_ifs <;> grind
    simp_rw [h]
    simp [sum_add_distrib,two_mul]
  unfold Gap.cost
  rw [hh]
  ring


theorem cross (hx : Gap.Feasible G t) (S : Finset V) :
    (∑ e, if L.a e ∈ S ↔ L.b e ∈ S then (0:ℝ) else t (L.a e) (L.b e)) = Gap.cut t S := by
  let z := fun i j => if i ∈ S ↔ j ∈ S then (0:ℝ) else t i j
  have hsym (i j) : z i j = z j i := by unfold z; exact if_congr iff_comm rfl (hx.symm i j)
  have hsupp (i j) (h : ¬ G.Adj i j) : z i j = 0 := by simp [z,hx.supp _ _ h]
  change (∑ e, z (L.a e) (L.b e)) = _
  rw [L.capacity hsym hsupp,Gap.cost,← sum_add_sum_compl S]
  have h₁ : ∑ i ∈ S, Gap.deg z i = Gap.cut t S := by
    apply sum_congr rfl
    intro i hi
    rw [Gap.deg,← sum_add_sum_compl S]
    rw [sum_eq_zero (fun j hj => by simp [z,hi,hj]),zero_add]
    exact sum_congr rfl (fun j hj => by simp [z,hi,mem_compl.mp hj])
  have h₂ : ∑ i ∈ Sᶜ, Gap.deg z i = Gap.cut t S := by
    rw [Gap.cut,sum_comm (s:=S)]
    apply sum_congr rfl
    intro i hi
    rw [Gap.deg,← sum_add_sum_compl S]
    rw [sum_eq_zero (s:=Sᶜ) (fun j hj => by simp [z,mem_compl.mp hi,mem_compl.mp hj]),add_zero]
    exact sum_congr rfl (fun j hj => by simp [z,mem_compl.mp hi,hj,hx.symm i j])
  rw [h₁,h₂]
  ring
end Edges

namespace Block
variable {n : ℕ} {G : SimpleGraph (Fin n)} {x : Fin n → Fin n → ℝ}

def amount (H : MGraph) (p : ℕ → Prop) (w : ℕ → ℝ) (i : ℕ) :=
  if p (H.endsN i).1 ↔ p (H.endsN i).2 then (0:ℝ) else w i

def LocalLP (H : MGraph) (b : Entry) (w : ℕ → ℝ) : Prop :=
  (∀ i ∈ b.2.2, 0 ≤ w i) ∧
  ∀ p : ℕ → Prop, (∃ i ∈ b.2.1, p i) → (∃ j ∈ b.2.1, ¬p j) →
    2 ≤ (b.2.2.map (amount H p w)).sum

def weights (G : SimpleGraph (Fin n)) (x : Fin n → Fin n → ℝ) (i : ℕ) : ℝ :=
  if h : i < (ofSimpleGraph G).edges.length then
    x (leftEnd G ⟨i,h⟩) (rightEnd G ⟨i,h⟩) else 0

theorem sum_range (f : ℕ → ℝ) (k : ℕ) :
    ((List.range k).map f).sum = ∑ i : Fin k, f i.val := by
  rw [← List.sum_ofFn]
  congr 1
  apply List.ext_getElem <;> simp

theorem global_cost (hx : Gap.Feasible G x) :
    ((List.range (ofSimpleGraph G).edges.length).map (weights G x)).sum = Gap.cost x := by
  rw [sum_range,← (labels G).capacity hx.symm hx.supp]
  apply sum_congr rfl
  intro i _
  rw [weights,dite_eq_left i.isLt]
  rfl

end Block
end
end Poly
