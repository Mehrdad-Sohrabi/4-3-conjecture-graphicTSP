import Poly.MatchCutCost

/-! # Building a list of pair minima using ordinary undirected min-cut -/
namespace Poly.Matching.Cuts
open Finset
variable {V : Type} [DecidableEq V] {r : V} {f : Finset V → ℚ}
  {A B S : Finset V} {u v x y : V}

abbrev MinCut (V E : Type) := (E → V) → (E → V) → Point E → V → V → Finset V

variable {E : Type} [Fintype E] [Fintype V]

def MinCutOK (m : MinCut V E) : Prop :=
  ∀ (a b : E → V) (z : Point E), (∀ e, 0 ≤ z.r e) → ∀ u v, u ≠ v →
    Splits (m a b z u v) u v ∧
    ∀ S, Splits S u v → weight a b z (m a b z u v) ≤ weight a b z S

variable (a b : E → V) (z : Point E)

def leftEnd : E ⊕ V → V := Sum.elim a id

def rightEnd (r : V) : E ⊕ V → V := Sum.elim b (fun _ => r)

def perturbed (V : Type) [Fintype V] (z : Point E) : Point (E ⊕ V) :=
  ⟨Sum.elim (fun e => scale (V:=V) z * z.r e) (fun _ => 1),0⟩

theorem perturbed_ok (hr : r ∉ S) :
    weight (leftEnd a) (rightEnd b r) (perturbed V z) S = aug a b z S := by
  rw [weight_sum,Fintype.sum_sum_type,aug,weight_sum,mul_sum]
  simp [leftEnd,rightEnd,perturbed,hr,mul_ite]
  apply sum_congr rfl
  intro e _
  split <;> simp_all

def orient (r : V) (A : Finset V) := if r ∈ A then Aᶜ else A

theorem orient_out (r : V) (A : Finset V) : r ∉ orient r A := by
  unfold orient
  split <;> simp_all

theorem orient_split (r : V) (h : Splits A u v) : Splits (orient r A) u v := by
  unfold orient
  split
  · simp only [Splits,mem_compl,not_not] at *
    tauto
  exact h

theorem orient_eq (r : V) (A : Finset V) :
    weight a b z (orient r A) = weight a b z A := by
  unfold orient
  split
  · exact weight_compl _ _ _ _
  rfl

variable (r : V) (m : MinCut V (E ⊕ V))

def pairCut (p : V × V) :=
  orient r (m (leftEnd a) (rightEnd b r) (perturbed V z) p.1 p.2)

theorem pairCut_ok (hm : MinCutOK m) (hp : ∀ e, 0 ≤ z.r e) (hne : u ≠ v) :
    Best r (aug a b z) (pairCut a b z r m (u,v)) u v := by
  have hw (e) : 0 ≤ (perturbed V z).r e := by
    cases e with
    | inl e => exact mul_nonneg (scale_pos (V:=V) z).le (hp _)
    | inr _ => exact zero_le_one
  obtain ⟨h,hh⟩ := hm (leftEnd a) (rightEnd b r) _ hw u v hne
  refine ⟨orient_out _ _,orient_split _ h,?_⟩
  intro S hS hs
  rw [← perturbed_ok a b z hS,← perturbed_ok a b z (show r ∉ pairCut a b z r m (u,v)
    from orient_out _ _),pairCut,orient_eq]
  exact hh _ hs

def pairs (W : List V) := (W.product W).filter fun p => decide (p.1 ≠ p.2)

def pool (W : List V) := (pairs W).map (pairCut a b z r m)

theorem pool_ok (hm : MinCutOK m) (hp : ∀ e, 0 ≤ z.r e) {W : List V}
    (hw : ∀ i, i ∈ W) : Pool r (aug a b z) (pool a b z r m W) := by
  constructor
  · intro S hS
    obtain ⟨⟨u,v⟩,hh,rfl⟩ := List.mem_map.mp hS
    have hne : u ≠ v := of_decide_eq_true (List.mem_filter.mp hh).2
    exact ⟨u,v,pairCut_ok a b z r m hm hp hne⟩
  intro u v hne
  exact ⟨_,List.mem_map.mpr ⟨(u,v),by simp [pairs,hw,hne],rfl⟩,pairCut_ok a b z r m hm hp hne⟩

omit [Fintype V] [Fintype E] in
theorem pairs_length (W : List V) : (pairs W).length ≤ W.length * W.length := by
  unfold pairs
  rw [← List.length_product]
  apply List.length_filter_le

end Poly.Matching.Cuts
