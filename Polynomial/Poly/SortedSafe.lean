import Poly.SortedPorts
import Poly.SortedUngated

/-! # Pricing all simultaneously available exit pairs on ordinary circuits -/
namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Gap.Missing Gap.Accounts Poly.Outer.Direct Poly.Layout Poly.Repair Dispatch
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {k : C.Piece}
    {X : Wiring C.packing G} {d : Trim.Record} {w : Solution} {r : C.Piece} {v : Fin n}
    {P : Fin n → Finset X.Wire}

def CanHold (X : Wiring C.packing G) (k : C.Piece) :=
  ∃ i ∈ fiber k, ∃ T, Mandate.Eligible X.a X.b i (exitsAt X i) T

noncomputable def charge (X : Wiring C.packing G) (v : Fin n) (k : C.Piece) :=
  (X.outs k).card + if v ∉ fiber k ∧ ¬ CanHold X k then 1 else 0

def Priced (X : Wiring C.packing G) (v : Fin n) :=
  (∑ k, charge X v k) + 2 ≤ 2 * Fintype.card C.Piece + C.defect

theorem held_exact (hp : ∀ i, Mandate.Best X.a X.b i (exitsAt X i) (P i)) :
    Held X P k ↔ CanHold X k := by
  constructor
  · rintro ⟨i,hi,hc,_⟩
    exact ⟨i,hi,P i,(hp i).sound (card_pos.mp (by omega))⟩
  rintro ⟨i,hi,hT⟩
  obtain ⟨hc,hs,_⟩ := (hp i).sound ((hp i).finds hT)
  refine ⟨i,hi,hc,?_⟩
  intro e he
  obtain ⟨ha,hb⟩ := (mem_filter.mp (hs he)).2
  refine mem_filter.mpr ⟨mem_univ _,ha.symm ▸ hi,?_⟩
  intro hi'
  exact hb.ne (X.level_eq k hi' hi)

theorem service_exact (hp : ∀ i, Mandate.Best X.a X.b i (exitsAt X i) (P i)) :
    Service X v P ↔ Priced X v := by
  unfold Service Priced
  simp only [units,charge,held_exact hp,disjoint_singleton_right]

def Rated (C : Cover G) (d : Trim.Record) : Prop :=
  Circles C ∧ ∃ v : Fin n, ∀ X : Wiring C.packing G,
    Written d C X (layout (job d C (C.owner v))) → Priced X v

theorem gated (h : Trim.Recorded d C) (hg : TwoConnected G) (hn : 3 ≤ Fintype.card (Fin n))
    (hr : Rated C d) : Bounds C (candidates gates (graphInput G,d)) := by
  obtain ⟨hc,v,hp⟩ := hr
  obtain ⟨X,hw,hr,ho,_⟩ := layout_correct h hg hn (C.owner v)
  obtain ⟨P,hq,hb,hs⟩ := gates_spec h hw
  exact direct (r:=C.owner v) (v:=v) (f:=gates) h hw rfl hc rfl hr ho hq hb
    ((service_exact hs).mpr (hp X hw))

theorem affordable_pairs (hr : X.outs (C.owner v) = ∅)
    (hp : ∀ k, (X.outs k).card ≤ 1 ∨ (X.outs k).card = 2 ∧ CanHold X k) :
    Priced X v := by
  have hh (k : C.Piece) (_ : k ∈ univ) :
      charge X v k + (if k = C.owner v then 2 else 0) ≤ 2 := by
    by_cases hk : k = C.owner v
    · subst k
      have hv : v ∈ fiber (C.owner v) := mem_fiber.mpr rfl
      simp [charge,hv,hr]
    rw [ite_eq_right hk,charge]
    rcases hp k with h|⟨h,h'⟩
    · split <;> omega
    simp [h,h']
  have h := sum_le_sum hh
  rw [sum_add_distrib] at h
  unfold Priced
  apply le_trans _ (Nat.le_add_right _ _)
  simpa [mul_comm] using h

end Poly.Layout.Physical
