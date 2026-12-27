import Poly.RedRunCompute

namespace Poly.Layout.Physical
open Poly.Block Poly.Block.Matrix Poly.Repair Poly.Trim Poly.Layout GraphicTSP GraphicTSP.Input
open GraphicTSP.Search GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Poly.Weave Poly.Unlock Poly.Layout.Dispatch Poly.PrismCost

def redExtra (p : Layout.Input) (w : Solution) (i : ℕ) : Rows :=
  Weave.groupBy redPair p w i

def redStation (p : Layout.Input) (w : Solution) (i : ℕ) : Station :=
  let u := station p w i
  (u.1,u.2.1,u.2.2 ++ redExtra p w i)

theorem redExtra_time : ComputableInPolyTime (fun a : Desk => redExtra a.1.1 a.1.2 a.2)
    EDesk ER := by
  unfold redExtra Weave.groupBy
  exact group_time (f:=fun z => prepBy redPair z.1.1.1 z.1.1.2 z.1.2 z.2)
    (prep_time (f:=redPair) redPair_time)

theorem redStation_time : ComputableInPolyTime (fun a : Desk => redStation a.1.1 a.1.2 a.2)
    EDesk Weave.ES := by
  unfold redStation
  dsimp only
  exact station_time.fst'.prod (station_time.snd'.fst'.prod
    (listAppend' station_time.snd'.snd' redExtra_time))

theorem tables_append (s : Station) (r : Rows) :
    tables s ⊆ tables (s.1,s.2.1,s.2.2 ++ r) := by
  intro x hx
  simp only [tables,List.mem_cons,List.mem_append] at hx ⊢
  exact hx.imp_right fun h₁ => h₁.imp_right fun h₂ => h₂.imp_right fun h₃ =>
    h₃.imp_right fun h₄ => h₄.imp_right Or.inl

end Poly.Layout.Physical
