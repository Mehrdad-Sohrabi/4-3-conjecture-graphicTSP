import Poly.WeaveCode

namespace Poly.Weave
open Poly.Block Poly.Block.Matrix Poly.Repair Poly.Trim Poly.Layout GraphicTSP GraphicTSP.Input
open GraphicTSP.Search GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime

variable {α : Type} {e : α ↪ List Bool} {s : α → List ℕ} {i j : α → ℕ}
  {p : α → Common} {t A : α → Rows}

@[fun_prop] theorem values_time (ha : ComputableInPolyTime A e ER)
    (ht : ComputableInPolyTime t e ER) (hi : ComputableInPolyTime i e encUnary)
    (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => values (A x) (t x) (i x) (j x)) e encBool := by
  unfold ER EL at ha ht
  unfold values matrixEntry row
  polytime

@[fun_prop] theorem escape_time (hp : ComputableInPolyTime p e ECommon)
    (ha : ComputableInPolyTime A e ER) (hs : ComputableInPolyTime s e EL) :
    ComputableInPolyTime (fun x => escape (p x) (A x) (s x)) e encBool := by
  have hb := hp.fst'
  have hr := hp.snd'.fst'
  unfold EL at hr
  unfold escape endAt
  polytime

theorem valid_time : ComputableInPolyTime (fun p : Test × Rows => valid p.1 p.2)
    (encPair ET ER) encBool := by
  let h := fst ET ER
  have ha := h.fst'.fst'
  have hp := h.fst'.snd'
  have hs := h.snd'
  have ht := snd ET ER
  have hd := hp.snd'.snd'
  unfold valid
  polytime

theorem best_time : ComputableInPolyTime (fun u : Context × Offer => best u.1 u.2)
    (encPair EC EOffer) ER := by
  have ha := fst EC EOffer
  have hh := snd EC EOffer
  have he := fst (encPair EC EOffer) ER
  have hf := filterWithInput (test:=fun u : Context × Offer => valid (u.1,u.2.1)) hh.snd'
    (valid_time.comp ((he.fst'.prod he.snd'.fst').prod (snd _ _)))
  have hn := (length_list EL).comp he.fst'.fst'
  exact optionGetDWithInput (argminBy' (key:=fun u : Context × Offer => score u.1.1.length)
    hf (score_time hn (snd _ _)) unary_lt) (const [])

theorem combine_time : ComputableInPolyTime (fun u : Context × List Offer => combine u.1 u.2)
    (encPair EC (encList EOffer)) ER := by
  have ha := fst EC (encList EOffer)
  have ht := mapWithInput (f:=fun u : Context × List Offer => best u.1) (snd EC (encList EOffer))
    (best_time.comp ((fst _ _).fst'.prod (snd _ _)))
  exact Block.Pieces.add_time.comp (((length_list EL).comp ha.fst').prod ht)

theorem extract_time : ComputableInPolyTime (fun z : MGraph × Rows => extract z.1 z.2)
    (encPair encMGraph ER) (encList encBool) := by
  unfold extract matrixEntry ER EL
  polytime

theorem emit_time : ComputableInPolyTime (fun z : GraphInput × Row => emit z.1 z.2)
    (encPair encGraphInput ERow) (encList encBool) := by
  have hg := fst encGraphInput ERow
  have hr := snd encGraphInput ERow
  have hb := combine_time.comp (((hostRows_time.comp hg).prod hr.fst').prod hr.snd')
  have hc := extract_time.comp ((mgraphOfInput_polytime.comp hg).prod hb)
  exact hc

theorem machine : RunsInPolyTime (encPair encGraphInput ERow) (encList encBool)
    (fun z => emit z.1 z.2) := runsInPolyTime_of_computableInPolyTime emit_time

end Poly.Weave
