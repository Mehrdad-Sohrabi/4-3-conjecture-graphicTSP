import Poly.WeaveDue

/-! # Removing private flags from the machine interface

At an owned vertex, local parity and evenness cancel the owned labels and
leave precisely the incoming exterior incidences. At other vertices only
outgoing labels contribute. Hence the same local search applies before
and after a private substitution preserving the exterior row.
-/
namespace Poly.Weave
open Poly.Block Poly.Block.Matrix Poly.Repair Poly.Trim Poly.Layout GraphicTSP GraphicTSP.Input
open GraphicTSP.Search GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Gap Finset
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {t A : Rows} {s : List ℕ} {p : Common}
  {S : Finset (Fin n)} {base : Fin n} {h : Fin n → ℕ}
open Gap.Ear Gap.Contraction Gap.Labelled
variable {M : SimpleGraph (Fin n)} {X : Wiring M G} {k : Member M}
  {D : ↥X.labels → Bool} {B : X.Wire → Bool}
open Gap.Accounts Gap.Source

theorem due_eq (hx : Tracks X D p.2.2) (hs : elems n s = fiber k)
    (hb : ∀ d, B (.inr d) = D d) (v : Fin n) :
    load n p s v = ∑ e, if B e = true ∧ X.b e = v ∧
      ¬ (X.a e ∈ fiber k ↔ X.b e ∈ fiber k) then 1 else 0 := by
  rw [load,due,hx.2,Fintype.sum_sum_type]
  have hi (a : Plan.Interior M) : X.a (.inl a) ∈ fiber k ↔ X.b (.inl a) ∈ fiber k := by
    rw [mem_fiber,mem_fiber]
    exact (internal.mp a.property.1).2 ▸ Iff.rfl
  simp only [hi,not_true_eq_false,and_false,ite_false,sum_const_zero,zero_add]
  refine sum_congr rfl fun e _ => ?_
  have hl (i : Fin n) : i.val ∈ s ↔ i ∈ fiber k := by rw [← hs,mem_elems]
  have he (i j : Fin n) : (s.contains i.val != s.contains j.val) = true ↔ ¬ (i ∈ fiber k ↔ j ∈ fiber k) := by
    rw [bne_iff_ne,ne_eq,Bool.eq_iff_iff,List.contains_iff_mem,List.contains_iff_mem,hl,hl]
  simp only [hb,Bool.and_eq_true,beq_iff_eq,Fin.val_inj,he]
  rfl

theorem due_parity (hx : Tracks X D p.2.2) (hs : elems n s = fiber k)
    (hb : ∀ d, B (.inr d) = D d) (v : Fin n)
    (he : v ∈ fiber k → Even (chosen X.a X.b B v)) :
    Even (Accounts.bill X.a X.b (fiber k) B v + load n p s v) := by
  rw [due_eq hx hs hb]
  by_cases hv : v ∈ fiber k
  · rw [show Accounts.bill X.a X.b (fiber k) B v =
        ((inc X.a X.b v).filter fun e => X.a e ∈ fiber k ∧ B e).card from rfl]
    convert he hv using 1
    simp only [chosen,inc,filter_filter,card_filter]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    split_ifs <;> grind
  have eq : Accounts.bill X.a X.b (fiber k) B v = ∑ e, if B e = true ∧ X.b e = v ∧
        ¬ (X.a e ∈ fiber k ↔ X.b e ∈ fiber k) then 1 else 0 := by
    simp only [Accounts.bill,inc,filter_filter,card_filter]
    refine sum_congr rfl fun e _ => ?_
    split_ifs <;> grind
  rw [eq]
  exact ⟨_,rfl⟩

theorem feasible_of_local (hx : Tracks X D p.2.2) (hs : elems n s = fiber k)
    (hb : ∀ d, B (.inr d) = D d) (he : ∀ v ∈ fiber k, Even (chosen X.a X.b B v))
    {R : Finset (Fin n)} (hr : R ⊆ {base}) {m : Fin n → Fin n → ℕ}
    (hm : Local G X.a X.b (fiber k) R X.level B m) :
    Feasible G base X.level (fiber k) (load n p s) m := by
  refine ⟨hm.symm,hm.host,?_,?_⟩
  · intro i
    exact Nat.even_add.mpr ((Nat.even_add.mp (hm.parity i)).trans
      (Nat.even_add.mp (due_parity hx hs hb i (he i))))
  intro U hu hn ho
  exact hm.escape _ hu hn (disjoint_left.mpr fun _ hi hj =>
    ho ((mem_singleton.mp (hr hj)) ▸ hi))

end Poly.Weave
