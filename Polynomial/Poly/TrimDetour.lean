import Poly.TrimLocal
import Poly.PruneBridgeResult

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

variable {h : Recorded d C} {hw : Written d C X w} {D : List ℕ} {U : Finset (Fin n)}

def Unified (X : Wiring C.packing G) (k : C.Piece) (U : Finset (Fin n)) :=
  ∀ e ∈ X.outs k, ∀ i ∈ X.outs k, (X.a e ∈ U ↔ X.a i ∈ U)

def Detour (h : Recorded d C) (hw : Written d C X w) (D : List ℕ) :=
  ∀ e, ((encoding h hw).idx e).val ∈ D → ∀ U : Finset (Fin n), (X.a e ∈ U ↔ X.b e ∉ U) →
    ∀ j : X.Wire, (((encoding h hw).idx j).val ∉ D →
      X.a j ∈ fiber (C.owner (X.a e)) → X.b j ∈ fiber (C.owner (X.a e)) → Unified X (C.owner (X.a e)) U) →
      ∃ i, ((encoding h hw).idx i).val ∉ D ∧ i ≠ j ∧
        X.a i ∈ fiber (C.owner (X.a e)) ∧ X.b i ∈ fiber (C.owner (X.a e)) ∧ (X.a i ∈ U ↔ X.b i ∉ U)

theorem steady (hd : Detour h hw D) (L : ∀ k, Option (X.Pivot k))
    (hu : ∀ i, ((encoding h hw).idx i).val ∉ D → X.a i ∉ fiber k →
      (Batch.source L i ∈ U ↔ X.b i ∈ U)) {x y : Fin n}
    (he : C.owner x = C.owner y) (hx : C.owner x ≠ k) : x ∈ U ↔ y ∈ U := by
  let p (x : Fin n) := C.owner x ≠ k ∧ x ∈ U
  have hc (x y : Fin n) (ha : (Contraction.core C.packing).Adj x y) : p x ↔ p y := by
    have he : C.owner x = C.owner y := (internal.mp ha).2
    simp only [p,← he,and_congr_right_iff]
    intro hn
    obtain ⟨i,hi⟩ := X.kept ha
    change X.a i = x ∧ X.b i = y ∨ X.a i = y ∧ X.b i = x at hi
    have h₁ : C.owner (X.a i) = C.owner x := by grind
    have h₂ : C.owner (X.b i) = C.owner x := by grind
    by_contra hf
    have ht : X.a i ∈ U ↔ X.b i ∉ U := by grind
    obtain ⟨j,hj,h₃,h₄,h₅⟩ : ∃ j, ((encoding h hw).idx j).val ∉ D ∧
        X.a j ∈ fiber (C.owner x) ∧ X.b j ∈ fiber (C.owner x) ∧ (X.a j ∈ U ↔ X.b j ∉ U) := by
      by_cases hh : ((encoding h hw).idx i).val ∈ D
      · obtain ⟨j,hj,_,hj₁,hj₂,hj₃⟩ := hd i hh U ht i (fun h => (h hh).elim)
        rw [h₁] at hj₁ hj₂
        exact ⟨j,hj,hj₁,hj₂,hj₃⟩
      exact ⟨i,hh,mem_fiber.mpr h₁,mem_fiber.mpr h₂,ht⟩
    have ha' := mem_fiber.mp h₃
    have hh := hu j hj (fun h => hn (ha'.symm.trans (mem_fiber.mp h)))
    rw [(Batch.valid L).fixed _ (ha'.trans (mem_fiber.mp h₄).symm)] at hh
    tauto
  have hy : C.owner y ≠ k := fun e => hx (he.trans e)
  exact ⟨fun h => ((constant (p:=p) hc he).mp ⟨hx,h⟩).2,
    fun h => ((constant (p:=p) hc he).mpr ⟨hy,h⟩).2⟩

end Poly.Layout.Physical.Remote
