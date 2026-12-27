import Poly.SlimSolveForkBridge

/-! # Polynomial list of possible split vertices -/
namespace Poly.Slim.Fork
open GraphicTSP GraphicTSP.MGraph GraphicTSP.Input GraphicTSP.PolyTime Poly.Block
open Turing.MultiTapeTM ComputableInPolyTime Poly.Cut Finset

def menu (g : GraphInput) : Menu :=
  Near.select 1 g :: (mgraphOfInput g).verts.map (trial (mgraphOfInput g))

theorem menu_time : ComputableInPolyTime menu encGraphInput encMenu := by
  exact cons' (Near.select_time 1) ((mapWithInput (GraphicTSP.Matching.verts'
    (id' : ComputableInPolyTime id encMGraph encMGraph)) trial_time).comp mgraphOfInput_polytime)

def choice (g : GraphInput) := pick (mgraphOfInput g) (menu g)

theorem choice_time : ComputableInPolyTime choice encGraphInput (encList encUnary) :=
  pick_time.comp (g:=fun g => (mgraphOfInput g,menu g)) (mgraphOfInput_polytime.prod menu_time)

def rows (g : GraphInput) := Repair.mat (mgraphOfInput g) (choice g)

theorem rows_time : ComputableInPolyTime rows encGraphInput Trim.ER :=
  Repair.mat_time.comp (g:=fun g => (mgraphOfInput g,choice g))
    (mgraphOfInput_polytime.prod choice_time)

def localSolve (p : Call) := globalWrite (p,rows (relabel p))

theorem local_time : ComputableInPolyTime localSolve encCall (encList encUnary) :=
  globalWrite_time.comp (g:=fun p => (p,rows (relabel p)))
    (id'.prod (rows_time.comp relabel_time))

def perBlock (k : ℕ) : Routine := fun p =>
  if p.2.2.2.length ≤ max 9 k then exactBlock (max 9 k) p else localSolve p

theorem block_time (k : ℕ) : ComputableInPolyTime (perBlock k) encCall (encList encUnary) := by
  have hl : ComputableInPolyTime (fun p : Call => p.2.2.2.length) encCall encUnary := by
    unfold encCall encEntry
    polytime
  exact ComputableInPolyTime.ite_decide (unary_le' hl (const _)) (exact_time _) local_time

theorem menu_trial {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    trial (ofSimpleGraph G) v.val ∈ menu (graphInput G) := by
  rw [menu,mgraphOfInput_graphInput]
  exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨v.val,List.mem_range.mpr v.isLt,rfl⟩)

end Poly.Slim.Fork
