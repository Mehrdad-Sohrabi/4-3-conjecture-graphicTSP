import Poly.InsideBlocker

namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Poly.Repair Dispatch Trim Poly.Weave Poly.Kernel Poly.Weave.Hybrid
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
  {X : Wiring C.packing G} {w : Solution} {r k : C.Piece} {v : Fin n}
  {P : Fin n → Finset X.Wire} {l : Coupling.Law (List Bool)}
  {a b c : ↥(fiber k)}

open Gap.Ear.Wiring

/-- A closed rim exceeding the regular allowance has odd size, exactly one
below the worst-case exit charge. -/
theorem closed_tight (hc : Mandate.ClosedSite X k (Mandate.rate X k))
    (hu : ¬ Mandate.ClosedSite X k (base k)) :
    (fiber k).card = 2 * (X.outs k).card + 1 ∧ Mandate.rate X k = base k + 1 := by
  obtain ⟨W,hW,hh⟩ := hc
  have hq : base k < 3 * ((fiber k).card : ℝ) + Mandate.exitFee X k :=
    lt_of_not_ge fun hf => hu ⟨W,hW,hf⟩
  have hr : Mandate.rate X k = base k + 1 := by
    have hs := hq.trans_le hh
    unfold Mandate.rate at hs ⊢
    split_ifs at hs ⊢ <;> linarith
  refine ⟨?_,hr⟩
  rw [hr] at hh
  unfold base Mandate.exitFee at hh hq
  have hl : 2 * (X.outs k).card + 1 ≤ (fiber k).card := by
    exact_mod_cast (show 2 * ((X.outs k).card : ℝ) + 1 ≤ ((fiber k).card : ℝ) by linarith)
  have hu' : (fiber k).card < 2 * (X.outs k).card + 2 := by
    exact_mod_cast (show ((fiber k).card : ℝ) < 2 * ((X.outs k).card : ℝ) + 2 by linarith)
  omega

def LimitGap (X : Wiring C.packing G) (r k : C.Piece) :=
  ¬ InternalDue X r k ∧
  ((k ≠ r ∧ C.Ordinary k ∧ ¬ Mandate.ThreeSite X k (base k) ∧
    ¬ Mandate.ClosedSite X k (base k) ∧
      (Mandate.TwoSite X k (Mandate.rate X k) ∨
       (Nonempty (X.Pivot k) ∧ ∀ L : X.Pivot k, ¬ C.packing.Adj (X.a L.e) (X.a L.d)) ∨
       (Mandate.ClosedSite X k (Mandate.rate X k) ∧
        (fiber k).card = 2 * (X.outs k).card + 1 ∧ Mandate.rate X k = base k + 1))) ∨
    (¬ C.Ordinary k ∧ RingBarrier X r k))

theorem pay_limit (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (hv : C.owner v = r) (hz : Outer.Bundled (encoding h hw) P l)
    (hi : ∀ y ∈ fiber k, P y = X.requestAt k y)
    (ha : Mandate.Remaining X r k) (hn : ¬ LimitGap X r k) :
    InnerEarns d X w v l k (limit r k) := by
  by_cases hd : InternalDue X r k
  · exact internal_due_rows h hw hm hv hz hi hd
  by_cases ho : C.Ordinary k
  case neg =>
    rcases ring_branch hm ha ho with he|he
    · exact (hd (he.due hm)).elim
    exact (hn ⟨hd,.inr ⟨ho,he⟩⟩).elim
  obtain ⟨hk,ht⟩ : k ≠ r ∧ (Mandate.Terminal X k (Mandate.rate X k) ∨
      Nonempty (X.Pivot k) ∧ base k ≤ Mandate.rate X k) := by
    rcases ha with ⟨_,_,hc,_⟩|⟨hk,_,ht⟩|⟨_,hh,_⟩
    · exact (hc.2.1 (Cover.Installed.closed_circle X ho)).elim
    · exact ⟨hk,ht⟩
    exact (hh ho).elim
  have hl : base k ≤ limit r k := by
    simp [limit,hk]
  apply InnerEarns.mono _ hl
  by_cases ht' : Mandate.ThreeSite X k (base k)
  · exact internal_trio h hw hm hk hz hi ho ht'
  by_cases hc : Mandate.ClosedSite X k (base k)
  · exact closed_rows h hw (down hm.1 hm.2.1) hz (hm.2.1 k hk) ho hc
  exfalso
  apply hn
  refine ⟨hd,.inl ⟨hk,ho,ht',hc,?_⟩⟩
  rcases ht with (hx|hx|hx)|⟨hp,_⟩
  · exact .inl hx
  · exact (ht' (trio_base hx)).elim
  · exact .inr (.inr ⟨hx,closed_tight hx hc⟩)
  exact .inr (.inl ⟨hp,fun L ha => hd (pivot_adjacent hm hk ho L ha)⟩)

def ClearRoot (d : Record) (C : Cover G) (r : C.Piece) :=
  let w := layout (job d C r)
  ∀ X : Wiring C.packing G, Written d C X w → Normal X r →
    ∀ k, Leaves d C w r k → Mandate.Remaining X r k → ¬ LimitGap X r k

theorem clear_paid (hs : ClearRoot d C r) : InteriorPaid C d := by
  refine ⟨r,?_⟩
  intro j w l h X hw hm _ ha v hv Q hz hi
  refine ⟨limit r,?_,le_rfl⟩
  intro k hk
  exact pay_limit h hw hm hv hz (hi k hk) (ha k hk) (hs X hw hm k hk (ha k hk))

end Poly.Layout.Physical
