import Poly.UnlockPatch
namespace Poly.Unlock
open GraphicTSP GraphicTSP.Matching GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Poly.Block Poly.Trim Poly.Layout Poly.PrismCost Poly.Repair
open Gap Gap.Replacement

theorem scan_time : ComputableInPolyTime (fun z : Route × ℕ => sheet z.1 z.2) EX ER := by
  have hr := fst ERoute encUnary
  have hx := snd ERoute encUnary
  have hp := hr.snd'.fst'
  have hs := sub_time.comp ((hr.fst'.prod (hp.prod hp)).prod (hx.prod hr.snd'.snd'))
  have hw := seek_time.comp (hs.prod (hp.prod hx))
  have hv : ComputableInPolyTime (fun x : PrismCost.Edges => x.reverse) encEdges encEdges := by
    unfold encEdges;polytime
  exact draw_time.comp (((length_list EL).comp hr.fst').prod (hv.comp hw))

theorem fill_time {α : Type} {enc : α ↪ List Bool} {f : α → ℕ → ℕ → ℕ} {d : α → ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hf : ComputableInPolyTime (fun z : (α × ℕ) × ℕ => f z.1.1 z.1.2 z.2)
      (encPair (encPair enc encUnary) encUnary) encUnary) :
    ComputableInPolyTime (fun z => fill (d z) (f z)) enc ER := by
  have hr : ComputableInPolyTime (fun z => List.range (d z)) enc EL := by unfold EL; polytime
  exact mapWithInput (f:=fun z i => (List.range (d z)).map (f z i)) hr
    (mapWithInput (f:=fun z => f z.1 z.2) (hr.comp (fst _ _)) hf)

theorem transact_time : ComputableInPolyTime
    (fun z : Route × Edge × Rows × Rows => transact z.1 z.2.1 z.2.2.1 z.2.2.2)
    (encPair ERoute (encPair encE EP)) ER := by
  unfold transact
  apply fill_time
  · unfold ERoute ER EL; polytime
  unfold link Coupling.Ring.remove matrixEntry ERoute encE EP ER EL
  fun_prop

theorem patch_by_time {f : Route → Edge → Rows → Rows → Rows} {g : Route → ℕ → Rows}
    (hf : ComputableInPolyTime (fun z : Route × Edge × Rows × Rows => f z.1 z.2.1 z.2.2.1 z.2.2.2)
      (encPair ERoute (encPair encE EP)) ER)
    (hg : ComputableInPolyTime (fun z : Route × ℕ => g z.1 z.2) EX ER) : ComputableInPolyTime
    (fun z : ((Route × ℕ) × Rows) × Edge => patchBy f g z.1.1.1 z.1.1.2 z.1.2 z.2)
    (encPair (encPair EX ER) encE) ER := by
  have hw := fst (encPair EX ER) encE
  have hr := hw.fst'.fst'
  have hx := hw.fst'.snd'
  have he := snd (encPair EX ER) encE
  exact hf.comp ((hr.fst'.prod (hr.snd'.fst'.prod hx)).prod
    (he.prod (hw.snd'.prod (hg.comp hw.fst'))))

theorem sheets_by_time {f : Route → ℕ → Rows → Edge → Rows}
    (hf : ComputableInPolyTime
      (fun z : ((Route × ℕ) × Rows) × Edge => f z.1.1.1 z.1.1.2 z.1.2 z.2)
      (encPair (encPair EX ER) encE) ER) : ComputableInPolyTime
    (fun z : (Route × ℕ) × Rows => sheetsBy f z.1.1 z.1.2 z.2) (encPair EX ER) EB := by
  have h := pairs_time.comp (fst EX ER).fst'.fst'
  exact cons' (snd _ _) (mapWithInput (f:=fun z => f z.1.1 z.1.2 z.2) h hf)

theorem listed_time : ComputableInPolyTime listed encMGraph EB :=
  mapWithInput (f:=Repair.mat) Suppress.menu_time mat_time

theorem minusOne_time : ComputableInPolyTime (fun z : Route × ℕ => minusOne z.1 z.2) EX ERoute := by
  unfold minusOne EX ERoute encE
  fun_prop

theorem shortcut_by_time {f : Route → Trim.Pair} (hf : ComputableInPolyTime f ERoute EP) :
    ComputableInPolyTime (shortcutBy f) ERoute EB :=
  cons' (edges_time.comp (fst _ _)) (cons' hf.fst'
    (cons' (close_time.comp (id'.prod hf.snd')) (const [])))

theorem pool_by_time {f : Route → List Rows} {g : Route → ℕ → Rows → List Rows}
    (hf : ComputableInPolyTime f ERoute EB)
    (hg : ComputableInPolyTime (fun z : (Route × ℕ) × Rows => g z.1.1 z.1.2 z.2) (encPair EX ER) EB) :
    ComputableInPolyTime (fun z : Route × ℕ => poolBy f g z.1 z.2) EX EB := by
  have hl := listed_time.comp (graph_time.comp (fst ERoute encUnary).fst')
  have hs := flatMapWithInput (f:=fun z => g z.1 z.2) hl hg
  exact (listAppend _).comp ((hf.comp minusOne_time).prod hs)

theorem expanded_by_time {f : Route → ℕ → List Rows}
    (hf : ComputableInPolyTime (fun z : Route × ℕ => f z.1 z.2) EX EB) :
    ComputableInPolyTime (expandedBy f) ERoute EM := by
  have hr : ComputableInPolyTime (fun z : Route => List.range z.1.length) ERoute EL := by
    unfold ERoute ER EL;polytime
  exact mapWithInput (f:=duo) (flatMapWithInput (f:=f) hr hf) duo_time

theorem expanded_time : ComputableInPolyTime expanded ERoute EM :=
  expanded_by_time (f:=pool) (pool_by_time (g:=sheets) (shortcut_by_time trial_time)
    (sheets_by_time (f:=patch) (patch_by_time (f:=transact) (g:=sheet) transact_time scan_time)))

theorem solve_time : ComputableInPolyTime solve ERoute EP := by
  have h := (listAppend _).comp (search_time.prod expanded_time)
  exact choose_time.comp (id'.prod ((listAppend _).comp (h.prod (expanded_time.comp rev_time))))

end Poly.Unlock
