import Poly.TrimDetour

namespace Poly.Layout.Physical.Remote
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Dispatch Trim Poly.Layout.Physical Gap.Ear.Wiring Gap.Missing Gap.Accounts
open Turing.MultiTapeTM ComputableInPolyTime Gap.Links Gap.Labelled Gap.Circle.Stem
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G}
    {X : Wiring C.packing G} {d : Record} {w : Solution} {r k : C.Piece}
    {v : Fin n} {S : List ℕ} {T : Rows} {P : Fin n → Finset X.Wire}
    {L : ∀ k, Option (X.Pivot k)}

open Poly.Kernel Poly.Outer.Direct Poly.Weave Poly.Repair ArmPay

variable {f : Desk → Station} {g : Job × Solution → Rows} {l : Coupling.Law (List Bool)}
    {Q : Fin n → Finset X.Wire}

open Gap.Source
variable {h : Recorded d C} {hw : Written d C X w} {D : List ℕ}

def Supports (X : Wiring C.packing G) (k : C.Piece) (H : SimpleGraph ↥(fiber k)) :=
  Shore.ConnectedOn H univ 2 ∨ ∃ p q, Region H p q ∧
    (∃ e ∈ X.outs k, X.a e = p.val) ∧ (∃ e ∈ X.outs k, X.a e = q.val)

theorem enough_edges {H : SimpleGraph ↥(fiber k)} {U : Finset (Fin n)}
    {x y : ↥(fiber k)} (hs : Supports X k H) (hp : x.val ∈ U ↔ y.val ∉ U)
    (Z : Finset ↥(fiber k)) (hz : ∀ v, v ∈ Z ↔ v.val ∈ U) :
    1 ≤ Shore.d H Z ∧ (Unified X k U → 2 ≤ Shore.d H Z) := by
  have hi : Z.Nonempty ∧ Zᶜ.Nonempty := by
    by_cases h : x.val ∈ U
    · exact ⟨⟨x,(hz _).mpr h⟩,⟨y,mem_compl.mpr (mt (hz _).mp (hp.mp h))⟩⟩
    exact ⟨⟨y,(hz _).mpr (of_not_not (mt hp.mpr h))⟩,⟨x,mem_compl.mpr (mt (hz _).mp h)⟩⟩
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := hi
  rcases hs with h|⟨p,q,hr,⟨e,he,hp'⟩,⟨f,hf,hq'⟩⟩
  · have ht := h Z a (mem_univ _) ha b (mem_univ _) (mem_compl.mp hb)
    exact ⟨by omega,fun _ => ht⟩

  constructor
  · by_contra! hn
    have hz' : Shore.d H Z = 0 := by omega
    have hc (i j) (_ : Inner p q i ∨ Inner p q j) (hi : H.Adj i j) : i ∈ Z ↔ j ∈ Z := by
      have hw (i j) (hij : H.Adj i j) (hi : i ∈ Z) (hj : j ∉ Z) : False := by
        let E := (Z ×ˢ Zᶜ).filter (fun a => H.Adj a.1 a.2)
        have hh : E.card = Shore.d H Z := by
          unfold E Shore.d Gap.cut
          rw [card_filter,sum_product]
          rfl
        exact (card_pos.mpr (show E.Nonempty from ⟨(i,j),mem_filter.mpr
          ⟨mem_product.mpr ⟨hi,mem_compl.mpr hj⟩,hij⟩⟩)).ne' (hh.trans hz')
      exact ⟨fun h => Classical.byContradiction (hw i j hi h),fun h => Classical.byContradiction (hw j i hi.symm h)⟩
    exact (mem_compl.mp hb) ((hr.constant (fun i => i ∈ Z) hc a b).mp ha)
  intro hu
  have h := hu _ he _ hf
  rw [hp',hq',← hz,← hz] at h
  by_cases hn : p ∈ Z
  · rw [← Shore.flip H Z]
    exact hr.cuts _ ⟨b,hb⟩ (by simp [hn]) (by simp [h.mp hn])
  exact hr.cuts _ ⟨a,ha⟩ hn (mt h.mpr hn)

end Poly.Layout.Physical.Remote
