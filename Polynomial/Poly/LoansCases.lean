import Poly.LoansSweep
import Poly.LoansScore

/-! # Local obligations for the changed selection

The nonroot ordinary members have already been priced together in the
computed layout. An extra test is needed only where an untagged member
has a terminal discount and lacks a direct discount. -/
namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input Finset Gap Gap.Ear Gap.Contraction Gap.Ear.Wiring
open Gap.Missing Gap.Accounts Poly.Outer.Direct Poly.Layout Poly.Repair Dispatch Trim
open Poly.Weave Poly.Kernel
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r : C.Piece}
    {k : C.Piece} {P : Fin n → Finset X.Wire} {v : Fin n}

namespace Loans

def Borrow (d : Record) (X : Wiring C.packing G) (w : Solution) (r k : C.Piece) :=
  ¬ Leaves d C w r k ∧ k ≠ r ∧ C.Ordinary k ∧
    ¬ Mandate.Price X k false (base k - 1) ∧ Mandate.Terminal X k (base k - 1)

def LocalCosts (d : Record) (X : Wiring C.packing G) (w : Solution) (r : C.Piece) (v : Fin n) :=
  (∀ k, Leaves d C w r k → Remainder d X r w v k (invoice X r k)) ∧
  (∀ k, Borrow d X w r k → Remainder d X r w v k (base k - 1))

theorem tag_iff (h : Recorded d C) (hw : Written d C X w)
    (hd : 0 < (Outer.joint (recipe (job d C r) w).1).den) :
    name d C k ∈ tags (job d C r) w v.val ↔
      Leaves d C w r k ∨ k ≠ r ∧ Remainder d X r w v k (base k - 1) := by
  rw [tags,List.mem_append,choices,List.mem_filter]
  simp only [job,name_mem h k,true_and,Bool.and_eq_true,Bool.not_eq_true',
    ← Bool.not_eq_true,beq_iff_eq,(name_inj h).eq_iff]
  exact or_congr Iff.rfl (and_congr_right fun _ => exact_test h hw hd)

theorem tagged (hx : LocalCosts d X w r v)
    (ht : Leaves d C w r k ∨ k ≠ r ∧ Remainder d X r w v k (base k - 1)) :
    Remainder d X r w v k (invoice X r k) := by
  rcases ht with ht|⟨he,hh⟩
  · exact hx.1 k ht
  exact hh.mono (invoice_floor he)

theorem untagged (h : Recorded d C) (hw : Written d C X w)
    (ho : Downward X) (hp : LocalPlan h hw r P)
    (hv : rootOf d X w r v k P)
    (hx : LocalCosts d X w r v)
    (ht : ¬(Leaves d C w r k ∨ k ≠ r ∧ Remainder d X r w v k (base k - 1))) :
    ∃ R ⊆ ({v} : Finset (Fin n)), Mode d (switches (job d C r) w) X k R (invoice X r k) P := by
  obtain ⟨hl,hs⟩ := not_or.mp ht
  obtain ⟨R,hR,hr⟩ := hv.resolve_left hl
  by_cases hc : 0 ≤ adjustment X r k
  · exact ⟨R,hR,mode_mono hr (le_add_of_nonneg_right hc)⟩
  have hneg := lt_of_not_ge hc
  unfold adjustment at hneg
  split at hneg
  · rename_i he
    obtain ⟨hne,hk⟩ := he
    obtain ⟨_,hm⟩ := low (sub_neg.mp hneg)
    by_cases hm' : Mandate.Price X k false (base k - 1)
    · exact ⟨∅,empty_subset _,mode_mono (discount h hw ho hp hne hk hm') (invoice_floor hne)⟩
    exact (hs ⟨hne,hx.2 k ⟨hl,hne,hk,hm',hm.resolve_left hm'⟩⟩).elim
  exact (lt_irrefl _ hneg).elim

end Loans
end Poly.Layout.Physical
