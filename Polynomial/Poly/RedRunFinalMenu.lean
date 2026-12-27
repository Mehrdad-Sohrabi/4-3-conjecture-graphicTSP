import Poly.RedRunWideRows
import Poly.RedManyMenu

namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Finset Gap Gap.Ear Gap.Contraction
open Poly.Layout Poly.Repair Dispatch Trim Poly.Weave Poly.Kernel Poly.Weave.Hybrid
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
  {X : Wiring C.packing G} {w : Solution} {r k : C.Piece} {v : Fin n}
  {P : Fin n → Finset X.Wire} {l : Coupling.Law (List Bool)}
  {a b c : ↥(fiber k)}

def redFinalStation (a : Desk) : Station :=
  let u := redWideStation a.1.1 a.1.2 a.2
  let s := redStation3 a.1.1 a.1.2 a.2
  (u.1,u.2.1,u.2.2 ++ s.2.2)

theorem redFinalStation_time : ComputableInPolyTime redFinalStation EDesk Weave.ES :=
  redWideStation_time.fst'.prod (redWideStation_time.snd'.fst'.prod
    (listAppend' redWideStation_time.snd'.snd' redStation3_time.snd'.snd'))

theorem redFinalStation_include (a : Desk) :
    tables (redStation a.1.1 a.1.2 a.2) ⊆ tables (redFinalStation a) :=
  List.Subset.trans (tables_append _ (redWeakExtra a.1.1 a.1.2 a.2))
    (List.Subset.trans (tables_append _ (redWideExtra a.1.1 a.1.2 a.2))
      (tables_append _ (redStation3 a.1.1 a.1.2 a.2).2.2))

def RedFinalEarns (d : Record) (X : Wiring C.packing G) (w : Solution) (v : Fin n)
    (l : Coupling.Law (List Bool)) (k : C.Piece) (z : ℝ) :=
  Earns G (fiber k) v X.level (rowAt G d w v l) (weight l)
    (redFinalStation (((graphInput G,d),w),name d C k)) z

theorem RedWideEarns.final {z : ℝ} (he : RedWideEarns d X w v l k z) :
    RedFinalEarns d X w v l k z := he.enlarge rfl rfl (tables_append _ _)

theorem tables_prepend (s : Station) (q : Rows) :
    tables s ⊆ tables (s.1,s.2.1,q ++ s.2.2) := by
  intro x hx
  simp only [tables,List.mem_cons,List.mem_append] at hx ⊢
  exact hx.imp_right fun h₁ => h₁.imp_right fun h₂ => h₂.imp_right fun h₃ =>
    h₃.imp_right fun h₄ => h₄.imp_right Or.inr

theorem RedEarns3.final {z : ℝ} (he : RedEarns3 d X w v l k z) :
    RedFinalEarns d X w v l k z :=
  he.enlarge rfl rfl (tables_prepend _ (redWideStation (graphInput G,d) w (name d C k)).2.2)

end Poly.Layout.Physical
