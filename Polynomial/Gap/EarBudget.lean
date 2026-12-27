import Gap.EarPrices

/-! # A pooled ear bound for arbitrary covers

The dynamic bound counts only actual exits. The static bound drops
all ordinary members before counting the others. Both bounds apply to
the host graph and use the same joint law for all members.
-/
noncomputable section
namespace Gap.Cover
open Finset Ear Contraction
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (C : Cover G)

def earDemand (r k : C.Piece) : ℕ :=
  if C.Ordinary k then 0 else
  (if Contraction.Plain k ∨ C.circlePart k then 0 else 1) + (if k = r then 0 else 1)

def EarBudgeted : Prop := ∃ r : C.Piece, ∑ k, C.earDemand r k ≤ C.defect + 2

end Gap.Cover

namespace Gap.Ear.Wiring
open Finset Labelled Accounts Missing Contraction
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {C : Cover G} (X : Wiring C.packing G) (r : C.Piece)

structure System : Prop where
  root : X.outs r = ∅
  classified : X.Classified ({r}ᶜ)

lemma System.limit (h : X.System r) (k : C.Piece) : X.extra k ≤ C.earDemand r k := by
  unfold extra Cover.earDemand
  by_cases hk : C.Ordinary k
  · simp [hk]
  by_cases he : k = r
  · subst k
    rw [h.root,card_empty]
    split_ifs <;> first | omega | tauto
  have hh := (h.classified.2 k (by simp [he]) hk).2.2
  split_ifs <;> first | omega | tauto

/-- The earlier members may be priced by any applicable local account.
    Only the ordinary members in T use the recursive ear construction. -/
theorem combine {T : Finset C.Piece} (h : X.Paid T) (hr : r ∉ T)
    (v : V) (m : C.Piece → ℕ)
    (hp : ∀ k ∉ T, GateCan G X.a X.b (fiber k) (if k = r then {v} else ∅)
      X.level (base k + 2 * m k - if k = r then 4 else 0)) :
    ∃ t, Tour G t ∧ 3 * length t ≤ 4 * ((Fintype.card V : ℝ) - 1) + 2 * (∑ k, m k : ℕ) := by
  let price (k) := base k + 2 * m k - if k = r then (4 : ℝ) else 0
  obtain ⟨t,ht,hh⟩ := X.complete h v (fun k => if k = r then {v} else ∅) price
    (fun _ _ => by split <;> simp) hp
  have hle : (∑ k ∈ T, base k) ≤ ∑ k ∈ T, price k := by
    refine sum_le_sum ?_
    intro k hk
    have he := ne_of_mem_of_not_mem hk hr
    simp [price,he]
  have hsum := add_le_add_left hle (∑ k ∈ Tᶜ, price k)
  have hb : ∑ k : C.Piece, base k = 4 * (Fintype.card V : ℝ) := by
    simp only [base,← mul_sum,← Nat.cast_sum,fiber,card_filter]
    rw [sum_comm]
    simp
  have heq : ∑ k, price k = 4 * (Fintype.card V : ℝ) + 2 * (∑ k, m k : ℕ) - 4 := by
    simp only [price,sum_sub_distrib,sum_add_distrib,hb,← mul_sum,← Nat.cast_sum,
      sum_ite_eq',mem_univ,ite_true]
  exact ⟨t,ht,by linarith [sum_add_sum_compl T price]⟩

theorem System.tour (h : X.System r) :
    ∃ t, Tour G t ∧ 3 * length t ≤
      4 * ((Fintype.card V : ℝ) - 1) + 2 * (∑ k, X.extra k : ℕ) := by
  obtain ⟨v,hv⟩ := Contraction.onto C.packing r
  refine X.combine r h.classified.1 (by simp) v X.extra ?_
  intro k hk
  by_cases he : k = r
  · subst k
    rw [ite_eq_left rfl,ite_eq_left rfl,show base r + 2 * X.extra r - 4 =
      base r - 4 + 2 * X.extra r by ring]
    exact X.root_price r h.root _ (mem_fiber.mpr hv)
  have hm : k ∈ ({r} : Finset C.Piece)ᶜ := by simp [he]
  have ho : ¬ C.Ordinary k := fun ho => hk (mem_filter.mpr ⟨hm,ho⟩)
  obtain ⟨hd,hl,hu⟩ := h.classified.2 k hm ho
  rw [ite_eq_right he,ite_eq_right he,sub_zero]
  exact X.open_price k ho hd hl hu

end Gap.Ear.Wiring

namespace Gap.Cover
open Finset Ear Contraction
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (C : Cover G)

theorem ear_system (hg : TwoConnected G) (hn : 3 ≤ Fintype.card V) (r : C.Piece) :
    ∃ X : Wiring C.packing G, X.System r := by
  obtain ⟨X,prev,ht⟩ := C.mixed_system hg hn r
  exact ⟨X,X.root_empty ht,X.timed_classified ht ⟨Subset.rfl,fun d _ => d.property⟩⟩

theorem mixed_tour (hg : TwoConnected G) (hn : 3 ≤ Fintype.card V) (r : C.Piece) :
    ∃ t, Tour G t ∧ 3 * length t ≤ 4 * ((Fintype.card V : ℝ) - 1) +
      2 * (∑ k, C.earDemand r k : ℕ) := by
  obtain ⟨X,h⟩ := C.ear_system hg hn r
  obtain ⟨t,ht,hh⟩ := h.tour X r
  have hle : ((∑ k, X.extra k : ℕ) : ℝ) ≤ (∑ k, C.earDemand r k : ℕ) := by
    exact_mod_cast sum_le_sum (s:=univ) fun k _ => h.limit X r k
  exact ⟨t,ht,by linarith⟩

theorem EarBudgeted.tour (hg : TwoConnected G) (hn : 3 ≤ Fintype.card V)
    (hb : C.EarBudgeted) :
    ∃ t, Tour G t ∧ 3 * length t ≤ 4 * (Fintype.card V : ℝ) + 2 * C.defect := by
  obtain ⟨r,hr⟩ := hb
  obtain ⟨t,ht,hh⟩ := C.mixed_tour hg hn r
  have hle : ((∑ k, C.earDemand r k : ℕ) : ℝ) ≤ (C.defect : ℝ) + 2 := by exact_mod_cast hr
  exact ⟨t,ht,by linarith⟩

end Gap.Cover
