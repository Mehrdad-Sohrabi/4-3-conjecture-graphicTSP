import Poly.ArcHostBase

/-! # A full host station with the earlier offers and the explicit cycle offers -/
namespace Poly.ArcHost
open Poly.Weave Poly.Trim Poly.Block Poly.Unlock Poly.Unlock.Register GraphicTSP
open GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Poly.Layout Poly.Layout.Physical Poly.Layout.Dispatch

theorem process_time {c : ℕ → MGraph → MGraph → List ℕ → List ℕ}
    (hc : ComputableInPolyTime
      (fun p : (ℕ × MGraph × MGraph) × List ℕ => c p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair encUnary (encPair encMGraph encMGraph)) EL) EL) :
    ComputableInPolyTime
    (fun z : ℕ × MGraph × Station => (tables z.2.2).map (c z.1 z.2.2.1.1 z.2.1))
    (encPair encUnary (encPair encMGraph Weave.ES)) ER := by
  let E := encPair encUnary (encPair encMGraph Weave.ES)
  have hs := snd encUnary (encPair encMGraph Weave.ES)
  have h := (fst encUnary (encPair encMGraph Weave.ES)).prod (hs.snd'.fst'.fst'.prod hs.fst')
  exact mapWithInput (f:=fun z : ℕ × MGraph × Station => c z.1 z.2.2.1.1 z.2.1)
    (tables_time.comp hs.snd') (hc.comp ((h.comp (fst E EL)).prod (snd E EL)))

theorem copied_time : ComputableInPolyTime
    (fun z : ℕ × MGraph × Station => copied z.1 z.2.1 z.2.2)
    (encPair encUnary (encPair encMGraph Weave.ES)) ER :=
  process_time (c:=carry) carry_time

theorem fresh_time : ComputableInPolyTime
    (fun z : MGraph × Rows => fresh z.1 z.2)
    (encPair encMGraph ER) ER := by
  have hl := cons' Mandate.solid_time ArcRun.menu_time
  exact mapWithInput (f:=fun z : MGraph × Rows => encodeRow z.1)
    (hl.comp (snd encMGraph ER))
    (encode_time.comp ((fst (encPair encMGraph ER) ER).fst'.prod (snd _ _)))

end Poly.ArcHost
