import Poly.TrimExit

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
open Gap.Slots
variable {p q c : ↥(fiber k)} {s : Trio} {B : X.Wire → Prop} [DecidablePred B]


abbrev leftAt {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} (X : Wiring C.packing G)
    (B : X.Wire → Prop) (e : Subtype B) := X.a e.val
abbrev rightAt {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} (X : Wiring C.packing G)
    (B : X.Wire → Prop) (e : Subtype B) := X.b e.val

set_option maxHeartbeats 400000 in
theorem inner_remains     (hd : ∀ e, ¬B e → X.a e ∈ fiber k ∧ X.b e ∈ fiber k)
    (hm : Separation.Nonseparable (induced (leftAt X B) (rightAt X B) (fiber k)))
    (he : ∀ i : ↥(fiber k), (Missing.inner (leftAt X B) (rightAt X B) (fiber k) i.val).Nonempty ∧
      (Missing.inner (leftAt X B) (rightAt X B) (fiber k) i.val).card ≤ 3)
    (hh : X.Active k p.val) :
    Safe (leftAt X B) (rightAt X B) p.val (fun e =>
      decide (e ∈ Missing.inner (leftAt X B) (rightAt X B) (fiber k) p.val)) := by
  have hl (e : X.Wire) := (X.physical e).ne
  have hf := retained_safe hl p.property hd hm
    (mask:=fun e => decide (e ∈ Missing.inner X.a X.b (fiber k) p.val))
    (fun _ h₁ _ h₂ => by simp [h₁,h₂]) (he p).1 hh
  convert hf using 1
  funext i
  simp [Missing.inner,Labelled.inc,leftAt,rightAt]

set_option maxHeartbeats 400000 in
theorem port_remains     (hd : ∀ e, ¬B e → X.a e ∈ fiber k ∧ X.b e ∈ fiber k)
    (hm : Separation.Nonseparable (induced (leftAt X B) (rightAt X B) (fiber k)))
    (he : ∀ i : ↥(fiber k), (Missing.inner (leftAt X B) (rightAt X B) (fiber k) i.val).Nonempty ∧
      (Missing.inner (leftAt X B) (rightAt X B) (fiber k) i.val).card ≤ 3)
    (hh : Safe X.a X.b p.val (fun e => decide (e ∈ Missing.ports X.a X.b (fiber k) p.val))) :
    Safe (leftAt X B) (rightAt X B) p.val (fun e =>
      decide (e ∈ Missing.ports (leftAt X B) (rightAt X B) (fiber k) p.val)) := by
  have hl (e : X.Wire) := (X.physical e).ne
  have hf := retained_safe hl p.property hd hm (mask:=fun e =>
    decide (e ∈ Missing.ports X.a X.b (fiber k) p.val))
    (by
      intro e he f hf
      simp [Missing.ports,mem_fiber.mp (mem_filter.mp he).2.2,mem_fiber.mp (mem_filter.mp hf).2.2])
    (he p).1 hh
  convert hf using 1
  funext i
  simp [Missing.ports,leftAt,rightAt]

end Poly.Layout.Physical.Remote
