import Poly.PruneJointMachine

/-! # Remapping the joint guarantee to the original wire type -/
namespace Poly.Outer.Pruned
open GraphicTSP Finset Poly.Coupling Poly.Kernel
open Gap.Labelled Gap.Accounts Gap.Missing
open scoped Classical
variable {V F : Type} {a b : F → V} {G : MGraph}
abbrev Live (d : Encoding a b G) (D : List ℕ) := {e : F // (d.idx e).val ∉ D}
variable [Fintype F] [DecidableEq F]

def restrict (d : Encoding a b G) (D : List ℕ) (Q : V → Finset F) (v : V) : Finset (Live d D) :=
  univ.filter fun e => e.val ∈ Q v

variable [DecidableEq V]

structure Spec (d : Encoding a b G) (D : List ℕ) (Q : V → Finset F) (p : Coupling.Law (List Bool)) : Prop where
  valid : Coupling.Valid p
  width : ∀ z ∈ p.cells, z.value.length = G.edges.length
  positive : ∀ i, 0 < weight p i
  unit : ∑ i, weight p i = 1
  even : ∀ i v, Even ((inc a b v).filter (fun e => d.row p i e)).card
  hits : ∀ i v, (Q v).card = 2 → ∃ e ∈ Q v, d.row p i e = true
  frequencies : ∀ v, (Q v).Nonempty →
    (∑ i, if flag (Q v) (d.row p i) then weight p i else 0) = 2 / 3
  off : ∀ i e, (d.idx e).val ∈ D → d.row p i e = false
  marginal : ∀ e, (d.idx e).val ∉ D →
    (∑ i, if d.row p i e then weight p i else 0) = 2 / 3

end Poly.Outer.Pruned
