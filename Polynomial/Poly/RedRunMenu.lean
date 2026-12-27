import Poly.RedRunInstall

namespace Poly.Layout.Physical
open Poly.Block Poly.Block.Matrix Poly.Repair Poly.Trim Poly.Layout GraphicTSP GraphicTSP.Input
open Poly.Weave Poly.Unlock Poly.Layout.Dispatch

theorem redStation_tables (p : Layout.Input) (w : Solution) (i : ℕ) :
    tables (station p w i) ⊆ tables (redStation p w i) :=
  tables_append (station p w i) (redExtra p w i)

theorem redStation_include {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    {v : Fin n} {level : Fin n → ℕ} {I : Type} [Fintype I] {r : I → Common}
    {wt : I → ℝ} {c : ℝ} {p : Layout.Input} {w : Solution} {i : ℕ}
    (hh : Earns G S v level r wt (station p w i) c) :
    Earns G S v level r wt (redStation p w i) c :=
  hh.enlarge rfl rfl (redStation_tables p w i)

end Poly.Layout.Physical
