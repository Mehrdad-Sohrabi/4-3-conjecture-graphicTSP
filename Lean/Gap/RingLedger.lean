import Gap.RingOrder

/-! # Price each member by its best available rule on this wiring -/
noncomputable section
namespace Gap.Cover
open Finset Ear Ear.Wiring Links Labelled Contraction Accounts
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
   {C : Cover G} {P : Plan C.packing G} {X : Wiring C.packing G}
   {T : Finset C.Piece} {k : C.Piece}

def actual (P : Plan C.packing G) (X : Wiring C.packing G) (T : Finset C.Piece) (k : C.Piece) :=
  if k ∈ T ∧ C.Ordinary k then 0 else
  min (C.allowance k + min (C.cycleTax P k) (C.pivotTax P k))
    (if k = P.tree.root then if X.Free k then 0 else X.extra k
     else if Contraction.Plain k then X.extra k
     else if C.Ordinary k then X.orderCost k else min (X.orderCost k) (X.extra k))

namespace Reached
 
private lemma either {m n : ℕ} {p : ℕ → Prop} (hm : p m) (hn : p n) : p (min m n) := by
  rcases le_total m n with h|h
  · rwa [min_eq_left h]
  rwa [min_eq_right h]

lemma actual_open (h : C.Reached P X T) (hg : TwoConnected G) (hne : k ≠ P.tree.root)
    (ht : k ∉ T.filter C.Ordinary) :
    X.Rate k ∅ (base k + 2 * actual P X T k) := by
  rw [actual,ite_eq_right (mt mem_filter.mpr ht),ite_eq_right hne]
  obtain ⟨hd,hl,hu⟩ := h.open_counts hne ht
  apply either (p:=fun n => X.Rate k ∅ (base k + 2 * (n:ℕ)))
  · rw [min_def]
    split
    · exact h.wide_rate hg hne ht
    exact h.pivot_rate hg hne ht
  left
  split
  · rename_i hp
    exact X.open_price k (fun ho => not_plain ho hp) hd hl hu
  rename_i hp
  have hi := X.order_rate k hp hd hl hu
  split
  · exact hi
  rename_i ho
  rw [min_def]
  split
  · exact hi
  exact X.open_price k ho hd hl hu

lemma actual_root (h : C.Reached P X T) :
    ∃ v ∈ fiber P.tree.root, GateCan G X.a X.b (fiber P.tree.root) {v} X.level
      (base P.tree.root + 2 * actual P X T P.tree.root - 4) := by
  let r := P.tree.root
  have hn : ¬(r ∈ T ∧ C.Ordinary r) := fun hh => h.kept _ (.inl rfl) hh.1
  have hl : ∃ v ∈ fiber r, GateCan G X.a X.b (fiber r) {v} X.level
      (base r - 4 + 2 * (if X.Free r then 0 else X.extra r : ℕ)) := by
    by_cases hf : X.Free r
    · have hp : ¬Contraction.Plain r := by
        obtain ⟨s,hs,_,hdeg,_⟩ := hf
        obtain ⟨e,he⟩ := card_pos.mp (show 0 < (X.insideAt r s).card by rw [hdeg];decide)
        obtain ⟨_,ha,hb⟩ := mem_filter.mp he
        exact fun h => (X.physical e).ne (h _ _ (mem_fiber.mp ha) (mem_fiber.mp hb))
      simpa [hf] using X.free_root r hf h.root hp
    obtain ⟨v,hv⟩ := Contraction.onto C.packing r
    rw [ite_eq_right hf]
    exact ⟨_,mem_fiber.mpr hv,X.root_price r h.root v (mem_fiber.mpr hv)⟩
  obtain ⟨v,hv,hp⟩ := hl
  refine ⟨v,hv,?_⟩
  rw [actual,ite_eq_right hn,ite_eq_left rfl]
  apply either (p:=fun n => GateCan G X.a X.b (fiber r) {v} X.level (base r + 2 * (n:ℕ) - 4))
  · rw [min_def]
    split
    · exact h.wide_root v hv
    by_cases ho : C.Ordinary r
    · apply GateCan.mono (X.root_price _ h.root v hv)
      rw [extra,ite_eq_left ho,Nat.cast_zero,mul_zero,add_zero,add_sub_right_comm]
      simp [r]; positivity
    rw [pivotTax,ite_eq_right (fun hh => ho hh.1)]
    exact h.root_price v hv
  rw [add_sub_right_comm]
  exact hp

theorem actual_rates (h : C.Reached P X T) (hg : TwoConnected G) :
    ∃ v, ∀ k ∉ T.filter C.Ordinary, X.Rate k (if k = P.tree.root then {v} else ∅)
      (base k + 2 * actual P X T k - if k = P.tree.root then 4 else 0) := by
  obtain ⟨v,_,hv⟩ := h.actual_root
  refine ⟨v,?_⟩
  intro k hk
  by_cases he : k = P.tree.root
  · subst k
    rw [ite_eq_left rfl,ite_eq_left rfl]
    exact .inl hv
  rw [ite_eq_right he,ite_eq_right he,sub_zero]
  exact h.actual_open hg he hk

theorem actual_tour (h : C.Reached P X T) (hg : TwoConnected G) :
    ∃ t, Tour G t ∧ 3 * length t ≤ 4 * ((Fintype.card V : ℝ) - 1) +
      2 * (∑ k, actual P X T k : ℕ) := by
  obtain ⟨v,hv⟩ := h.actual_rates hg
  exact X.combine_rates _ h.classified.1
    (fun hm => h.kept _ (.inl rfl) (mem_filter.mp hm).1) v _ hv

end Reached
end Gap.Cover
