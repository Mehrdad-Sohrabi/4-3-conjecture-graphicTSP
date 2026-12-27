import Gap.AccountsLight
import Gap.EarProtect

/-! # Ordinary cycles, paid cycles of all lengths and isolated plain maxima -/
noncomputable section
namespace Gap.Ear.Wiring
open Finset Links Labelled Accounts Contraction Missing
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {C : Cover G} (X : Wiring C.packing G)
  {K A U : Finset C.Piece} {side : Edge C.packing G → Bool} {B : Finset (Edge C.packing G)}
  {prev : Requests C.Piece (Edge C.packing G)}

def bill (k : C.Piece) :=
  if C.RingMember k ∨ Contraction.Plain k ∨ C.Ordinary k then X.extra k else 1

lemma cycle_one (k : C.Piece) (hn : ¬ C.RingMember k) (hp : ¬ Contraction.Plain k)
    (hd : X.Down k) (hl : 1 ≤ (X.outs k).card) (hu : (X.outs k).card ≤ 2)
    (hi : X.Separate k) : X.pay k (base k + 2) := by
  obtain ⟨e,he⟩ := card_pos.mp hl
  apply X.light k hp hd hu hi he
  intro d hd _
  have hv := (mem_filter.mp hd).2.1
  have ho : C.owner (X.a d) = k := mem_fiber.mp hv
  have hc : ¬ C.Corner (X.a d) := fun h => hn ⟨_,ho,h⟩
  have h := C.noncorner (i:=X.a d) (ho.symm ▸ hp) hc
  rw [insideAt,X.inner_card k _ hv,h.2,h.1]

structure PricedSystem (r : C.Piece) : Prop extends X.System r where
  protectedPlain : X.Protected ({r}ᶜ)
  separate : ∀ k, k ≠ r → ¬C.Ordinary k → ¬Contraction.Plain k → X.Separate k

theorem PricedSystem.tour (r : C.Piece) (h : X.PricedSystem r) :
    ∃ t, Tour G t ∧ 3 * length t ≤ 4 * ((Fintype.card V : ℝ) - 1) + 2 * (∑ k, X.bill k : ℕ) := by
  obtain ⟨v,hv⟩ := Contraction.onto C.packing r
  refine X.combine r h.classified.1 (by simp) v X.bill ?_
  intro k hk
  by_cases he : k = r
  · subst k
    rw [ite_eq_left rfl,ite_eq_left rfl,show base r + 2 * X.bill r - 4 =
      base r - 4 + 2 * X.bill r by ring]
    apply GateCan.mono (X.root_price r h.root _ (mem_fiber.mpr hv))
    have hl : X.extra r ≤ X.bill r := by
      unfold bill
      split
      · exact le_rfl
      unfold extra
      rw [h.root,card_empty]
      split_ifs <;> omega
    gcongr
  have hm : k ∈ ({r} : Finset C.Piece)ᶜ := by simp [he]
  have ho : ¬C.Ordinary k := fun ho => hk (mem_filter.mpr ⟨hm,ho⟩)
  obtain ⟨hd,hl,hu⟩ := h.classified.2 k hm ho
  rw [ite_eq_right he,ite_eq_right he,sub_zero,bill]
  split
  · exact X.open_price k ho hd hl hu
  rename_i hh
  push Not at hh
  simpa [pay] using X.cycle_one k hh.1 hh.2.1 hd hl hu (h.separate k he ho hh.2.1)

end Gap.Ear.Wiring

namespace Gap.Cover
open Finset Ear Contraction
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (C : Cover G)

theorem priced_system (hg : TwoConnected G) (hn : 3 ≤ Fintype.card V) (r : C.Piece) :
    ∃ X : Wiring C.packing G, X.PricedSystem r := by
  obtain ⟨X,hp,old,ht⟩ := C.protected_mixed hg hn r
  have hc : X.Control ({r}ᶜ) X.labels := ⟨Subset.rfl,fun d _ => d.property⟩
  exact ⟨X,⟨X.root_empty ht,X.timed_classified ht hc⟩,hp,fun k hk =>
    X.separate_timed ht hc k (by simp [hk])⟩

end Gap.Cover
