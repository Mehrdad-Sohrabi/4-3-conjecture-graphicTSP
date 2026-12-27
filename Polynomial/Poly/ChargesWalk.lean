import Poly.ChargesCost

/-! The polynomial-time implementation of a pricing construction.
The first argument builds the graph and local price tables. The
second expands a selected solution into physical candidates.
-/
namespace Poly.Charges
open GraphicTSP Turing.MultiTapeTM ComputableInPolyTime

abbrev Router := GraphInput → Input

def offers (plan : Router) (lift : Restore) (g : GraphInput) : Menu :=
  lift (g,select (plan g))

def walk (plan : Router) (lift : Restore) := fromMenu (offers plan lift)

variable {plan : Router} {lift : Restore}

theorem offers_time (hp : ComputableInPolyTime plan encGraphInput encIn)
    (hr : ComputableInPolyTime lift (encPair encGraphInput encBoolList) encMenu) :
    ComputableInPolyTime (offers plan lift) encGraphInput encMenu :=
  hr.comp (id'.prod (select_time.comp hp))

theorem walk_time (hp : ComputableInPolyTime plan encGraphInput encIn)
    (hr : ComputableInPolyTime lift (encPair encGraphInput encBoolList) encMenu) :
    RunsInPolyTime encGraphInput encVertexList (walk plan lift) :=
  fromMenu_time (offers_time hp hr)

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- The hypotheses are checked at the level of each possible
realization and an explicit sum of local budgets. -/
structure Specification (G : SimpleGraph (Fin n)) (lift : Restore)
    (H : MGraph) (D : List ℕ) (t : Table) : Prop where
  wf : H.WF
  bridge : H.NoBridge
  cubic : ∀ v ∈ D, H.deg v = 3
  labels : fits H t
  cost : (budget t : ℝ) ≤ 4 * (Gap.LP G - 1)
  expand : ∀ b : List Bool, H.EvenOn D (H.bits b) →
    ∃ l, Available G (lift (graphInput G,b)) l ∧ (l.sum : ℚ) ≤ actual t b

theorem discharge (hp : ComputableInPolyTime plan encGraphInput encIn)
    (hr : ComputableInPolyTime lift (encPair encGraphInput encBoolList) encMenu)
    (hs : ∀ {m : ℕ} (F : SimpleGraph (Fin m)), 4 ≤ m → F.Connected →
      2 * Gap.LP F + 1 < 3 * (m:ℝ) →
      let x := plan (graphInput F)
      Specification F lift x.1 x.2.1 x.2.2) :
    Solves (walk plan lift) := by
  apply by_bound (offers_time hp hr)
  intro m F hn hg hl
  have h := hs F hn hg hl
  let x := plan (graphInput F)
  obtain ⟨ha,hb⟩ := select_spec h.wf h.bridge h.cubic h.labels
  obtain ⟨l,⟨hm,ht⟩,hc⟩ := h.expand (select x) ha
  have hm' := (finish_spec (by omega) hg (offers plan lift (graphInput F))).2.2 l hm ht
  have hd : 3 * (l.sum : ℚ) ≤ budget x.2.2 :=
    le_trans (mul_le_mul_of_nonneg_left hc (by norm_num)) hb
  have he : 3 * (l.sum : ℝ) ≤ (budget x.2.2 : ℝ) := by exact_mod_cast hd
  exact le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm') (by norm_num)) (he.trans h.cost)

end Poly.Charges
