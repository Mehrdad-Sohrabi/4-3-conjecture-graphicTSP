import Poly.RedRunMasterRows

namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Poly.Repair Dispatch Trim Poly.Weave Poly.Kernel Poly.Weave.Hybrid
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
  {X : Wiring C.packing G} {w : Solution} {r k : C.Piece} {v : Fin n}
  {P : Fin n → Finset X.Wire} {l : Coupling.Law (List Bool)}
  {a b c : ↥(fiber k)}


open Poly.Unlock Poly.Outer.Direct

open Gap.Shore Gap.Adaptive Gap.Slots Gap.Ear.Wiring

theorem red_pair_prices (hm : Normal X r) (hv : C.owner v = r)
    (he : (X.outs k).card ≤ 2) :
    (4 * ((fiber k).card : ℝ) - 6 + toll X P v k ≤ limit r k) ∧
    ((C.allowance k = 0 → (X.outs k).card = 2 → Held X P k) →
    4 * ((fiber k).card : ℝ) - 4 + toll X P v k ≤ limit r k) := by
  by_cases hk : k = r
  · subst k
    simp [limit,base,toll,hm.1,mem_fiber.mpr hv]
    constructor <;> linarith [(Nat.cast_nonneg (α:=ℝ) (C.allowance r))]
  have he' : ((X.outs k).card : ℝ) ≤ 2 := by exact_mod_cast he
  simp only [limit,ite_eq_right hk,base,toll]
  have ha := Nat.cast_nonneg (α:=ℝ) (C.allowance k)
  constructor
  · split <;> linarith
  intro h
  by_cases hz : C.allowance k = 0
  · by_cases hc : (X.outs k).card = 2
    · simp [h hz hc,hc]
      linarith
    have hh : ((X.outs k).card : ℝ) ≤ 1 := by exact_mod_cast (show (X.outs k).card ≤ 1 by omega)
    split <;> linarith
  have hh : (1:ℝ) ≤ C.allowance k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
  split <;> linarith

theorem red_unlocked_rows (h : Recorded d C) (hw : Written d C X w) (hm : Normal X r)
    (hv : C.owner v = r) (hz : Outer.Bundled (encoding h hw) P l)
    (hp : PairState (C:=C) k d w v l a b) (ha : ActivePair X k a b)
    (hc : Mandate.Critical C k)
    (hh : ¬LockedSites (Contraction.inside k) a b)
    (he : 4 * ((fiber k).card : ℝ) - 4 + toll X P v k ≤ limit r k) :
    RedCoreEarns d X w v l k (limit r k) := by
  have hd (i : ↥(fiber k)) :
      (neigh (Contraction.inside k) i).card = 2 ∨ (neigh (Contraction.inside k) i).card = 3 := by
    rw [X.vertex_measure k Subset.rfl i]
    exact X.degree_range k (nonplain_ring k hc.1) i i.property
  have ho := down hm.1 hm.2.1
  have hx : v ∉ fiber k → X.Outlet k :=
    fun hn => hm.2.1 k (fun h => hn (mem_fiber.mpr (hv.trans h.symm)))
  have hb := X.internal_connected k (nonplain_ring k hc.1)
  have ht := (show Subcubic C.packing from C.subcubic).part (fiber k)
  rcases hd a with da|da
  · have h₁ := weak_pair h hw ho hx hz ha.1 hp hb ht da
    exact (RedEarns.mono (redStation_include h₁) he).core
  rcases hd b with db|db
  · have h₁ := weak_pair h hw ho hx hz ha.1.symm (reverse_state hp) hb ht db
    exact (RedEarns.mono (redStation_include h₁) he).core
  by_cases ht : Removable (Contraction.inside k) a
  · exact (red_weak_state h hw hm hv hz hp ha hc da ht he).wide.final.core
  have h₁ : Removable (Contraction.inside k) b := by_contra fun h₂ => hh ⟨da,db,ht,h₂⟩
  have h₂ : ActivePair X k b a := ⟨ha.1.symm,ha.2.2.1,ha.2.1,
    fun i hi h₁ h₂ => ha.2.2.2 i hi h₂ h₁⟩
  exact (red_weak_state h hw hm hv hz (reverse_state hp) h₂ hc db h₁ he).wide.final.core

end Poly.Layout.Physical
