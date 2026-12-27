import Poly.CoupleShowPair
import Poly.CoupleSourceCore
import Poly.KernelHub

/-! # The concrete splice equation on a computed child pair -/
namespace Poly.Coupling.Source
open GraphicTSP Stack Stack.Bits Finset Cut
variable {G : MGraph} {x y : List Bool} {S : Ids}

theorem splice_ok (h : Cut.Kernel G) (hs : Split G S)
    (hx : Regular (child G S true) x) (hy : Regular (child G S false) y)
    (he : Bits.read (wire G S).1.2 x = Bits.read (wire G S).2 y)
    (hl : x.length = (child G S true).edges.length) :
    let z := (op (wire G S)).splice (x,y)
    Regular G z ∧ cycles G z + (if pair G S then (if bit 0 x then 1 else 0) else 1) =
      cycles (child G S true) x + cycles (child G S false) y := by
  dsimp only
  by_cases hp : pair G S
  · have hh : bit 0 x = bit 0 y := by
      simpa [wire,front,hp,Bits.read,bit] using he
    rw [ite_eq_left hp]
    cases ha : bit 0 x
    · exact splice_off h hs hp hx hy ha (hh.symm.trans ha) hl
    exact splice_on h hs hp hx hy ha (hh.symm.trans ha) hl
  rw [ite_eq_right hp]
  exact splice_three h hs hp hx hy he (hub_ok h hs hp hx) hl

end Poly.Coupling.Source
