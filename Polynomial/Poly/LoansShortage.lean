import Poly.LoansSolver

/-! # Failure of the transfer schedules forces local shortfalls

The member witnessing a missed one-unit discount need not be one of the
original terminal members. The test on that member is executable. -/
namespace Poly.Layout.Physical.Loans
open GraphicTSP GraphicTSP.Input Finset Gap Gap.Ear Gap.Contraction Gap.Ear.Wiring
open Gap.Missing Gap.Accounts Poly.Outer.Direct Poly.Layout Poly.Repair Dispatch Trim
open Poly.Weave Poly.Kernel
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r : C.Piece}
    {k : C.Piece} {P : Fin n → Finset X.Wire} {v : Fin n}

def Missed (d : Record) (X : Wiring C.packing G) (w : Solution) (r : C.Piece)
    (v : Fin n) (k : C.Piece) :=
  k ≠ r ∧ C.Ordinary k ∧ ¬ Mandate.Price X k false (base k - 1) ∧
    Mandate.Terminal X k (base k - 1) ∧
    cheap (ask d C w v (Outer.joint (recipe (job d C r) w).1) k) = false

def Shortage (d : Record) (X : Wiring C.packing G) (w : Solution) (r : C.Piece)
    (v : Fin n) (k : C.Piece) :=
  Missed d X w r v k ∨ (Leaves d C w r k ∧ Outstanding X r k ∧
    0 ≤ adjustment X r k ∧ ¬ Remainder d X r w v k (invoice X r k))

theorem free (h : Recorded d C) (hw : Written d C X w)
    (hg : TwoConnected G) (hm : Normal X r) (hv : C.owner v = r)
    (hl : ∀ k, Leaves d C w r k → Mandate.Remaining X r k)
    (hx : ∀ k, ¬ Shortage d X w r v k) :
    LocalCosts d X w r v := by
  have ho := down hm.1 hm.2.1
  obtain ⟨P,hq,ht⟩ := local_plan h hw r
  have hz := valid_plan h hw _ hq (ht.safe ho (hm.plain_prices hg))
  have hd := hz.bitLaw.valid.den_pos
  have saved (k : C.Piece) (he : k ≠ r) (hk : C.Ordinary k)
      (hu : ¬ Mandate.Price X k false (base k - 1))
      (ht : Mandate.Terminal X k (base k - 1)) :
      Remainder d X r w v k (base k - 1) := by
    apply (exact_test h hw hd).mp
    by_contra hh
    exact hx k (.inl ⟨he,hk,hu,ht,by rw [← Bool.not_eq_true]; exact hh⟩)
  constructor
  · intro k hk
    by_cases hp : 0 ≤ adjustment X r k
    · by_cases hn : Outstanding X r k
      · exact Classical.byContradiction fun hb => hx k (.inr ⟨hk,hn,hp,hb⟩)
      exact (individual h hw hg hm hv hk (hl k hk) hn).mono (le_add_of_nonneg_right hp)
    have hneg := lt_of_not_ge hp
    unfold adjustment at hneg
    split at hneg
    · rename_i he
      obtain ⟨hne,hk'⟩ := he
      obtain ⟨_,hm⟩ := low (sub_neg.mp hneg)
      have hu : ¬ Mandate.Price X k false (base k - 1) := by
        intro hh
        exact (Mandate.passed_over h hw ho hne hk).1
          (Mandate.round_bill hh (not_plain hk') (by linarith))
      exact (saved k hne hk' hu (hm.resolve_left hu)).mono (invoice_floor hne)
    exact (lt_irrefl _ hneg).elim
  rintro k ⟨_,he,hk,hu,ht⟩
  exact saved k he hk hu ht

def ShortAt (d : Record) (C : Cover G) (r : C.Piece) :=
  let w := layout (job d C r)
  ∃ X : Wiring C.packing G, Written d C X w ∧ Normal X r ∧
    Mandate.Balanced X ({r} : Finset C.Piece)ᶜ ∧
    ∃ v : Fin n, C.owner v = r ∧ ∃ k, Shortage d X w r v k

theorem short_at (h : Recorded d C) (hg : TwoConnected G) (hf : ¬ LoansPaid C d)
    (r : C.Piece) : ShortAt d C r := by
  by_contra hn
  apply hf
  refine ⟨r,?_⟩
  intro w X hw hm hb hl v hv
  exact free h hw hg hm hv hl fun k hh => hn ⟨X,hw,hm,hb,v,hv,k,hh⟩

end Poly.Layout.Physical.Loans
