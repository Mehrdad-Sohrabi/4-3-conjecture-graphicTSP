import Poly.RelabelCover

/-! A single execution on an arbitrary connected graph computes the
block decomposition and the covers of all nontrivial blocks. Small
blocks carry the distinguished answer none and charge zero defect. -/
namespace Poly.Block.Reports
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime

abbrev Report := Entry × Option Trim.Record
abbrev encReport := encPair encEntry (encOption Trim.ERecord)

def analyze (p : Call) : Report :=
  (p.2,if 4 ≤ p.2.2.1.length then some (localCover p) else none)

def program (H : MGraph) : List Report :=
  (blocks (H,0)).map (fun b => analyze (H,b))

def run (g : GraphInput) := program (mgraphOfInput g)
def defect (p : Report) := (p.2.map fun d => d.2.1).getD 0

theorem analyze_time : ComputableInPolyTime analyze encCall encReport := by
  have hl : ComputableInPolyTime (fun p : Call => p.2.2.1.length) encCall encUnary := by
    unfold encCall encEntry; polytime
  refine (snd _ _).prod (ComputableInPolyTime.ite_decide
    (unary_le' (const 4) hl) ?_ (const none))
  have h := localCover_time
  fun_prop

theorem program_time : ComputableInPolyTime program encMGraph (encList encReport) := by
  have hb := isBlocksAlg_blocks.1.comp (g:=fun H : MGraph => (H,0))
    (id'.prod (const 0))
  exact mapWithInput hb analyze_time

theorem run_time : ComputableInPolyTime run encGraphInput (encList encReport) :=
  program_time.comp mgraphOfInput_polytime

variable {n : ℕ} {G : SimpleGraph (Fin n)} {b : Entry} {bs : Entries} {r : ℕ} {w : ℕ → ℝ}

theorem charge (hb : BlocksOK (ofSimpleGraph G) r bs) (hm : b ∈ bs)
    (hw : LocalLP (ofSimpleGraph G) b w) :
    (defect (analyze (ofSimpleGraph G,b)) : ℝ) ≤
      2 * ((b.2.2.map w).sum - (b.2.1.length : ℝ)) := by
  by_cases hn : 4 ≤ b.2.1.length
  · simp only [defect,analyze,hn,ite_true,Option.map_some,Option.getD_some]
    exact (localCover_ok hb hm hn).2 w hw
  let L := chart hb hm
  have hs : 2 ≤ Fintype.card (Verts b) := by rw [L.order]; exact L.size
  have he := (L.feasible hw).card_le hs
  rw [L.price,L.order] at he
  simp only [defect,analyze,hn,ite_false,Option.map_none,Option.getD_none,Nat.cast_zero]
  linarith

theorem charge_sum (hb : BlocksOK (ofSimpleGraph G) r bs)
    (hw : ∀ b ∈ bs, LocalLP (ofSimpleGraph G) b w)
    (ss : Entries) (hss : ss ⊆ bs) :
    let q := ss.map fun b => analyze (ofSimpleGraph G,b)
    ((q.map defect).sum : ℝ) ≤ 2 * (((ss.flatMap fun b => b.2.2).map w).sum -
      (((ss.flatMap fun b => b.2.1.erase b.1).length : ℝ) + ss.length)) := by
  induction ss with
  | nil => simp
  | cons b ss ih =>
    have hm := hss (List.mem_cons_self (a:=b) (l:=ss))
    have ht := charge hb hm (hw b hm)
    have hi := ih (fun _ hx => hss (List.mem_cons_of_mem _ hx))
    have hne := (chart hb hm).size
    have he : ((b.2.1.erase b.1).length : ℝ) = (b.2.1.length : ℝ) - 1 := by
      rw [List.length_erase_of_mem (hb.1 b hm).1,Nat.cast_sub (by omega),Nat.cast_one]
    simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.map_append,List.sum_append,
      List.length_append,List.length_cons,Nat.cast_add,Nat.cast_one,he]
    linarith

def Valid (G : SimpleGraph (Fin n)) (p : Report) : Prop :=
  ∃ L : Chart G p.1, (p.1.2.1.length < 4 ∧ p.2 = none) ∨
    (4 ≤ p.1.2.1.length ∧ Gap.TwoConnected L.labelled ∧
      ∃ d, p.2 = some d ∧ ∃! C : Gap.Cover L.labelled, Trim.Recorded d C)

theorem certified (hb : BlocksOK (ofSimpleGraph G) r bs) (hm : b ∈ bs) :
    Valid G (analyze (ofSimpleGraph G,b)) := by
  refine ⟨chart hb hm,?_⟩
  by_cases hn : 4 ≤ b.2.1.length
  · right
    exact ⟨hn,(chart hb hm).two (hb.1 b hm).2.2.2.2.2 hn,
      _,by simp [analyze,hn],(localCover_ok hb hm hn).1⟩
  left
  exact ⟨lt_of_not_ge hn,by simp [analyze,hn]⟩

theorem all_blocks :
    RunsInPolyTime encGraphInput (encList encReport) run ∧
    ∀ {n : ℕ} (G : SimpleGraph (Fin n)), 2 ≤ n → G.Connected →
      let q := run (graphInput G)
      q.map Prod.fst = blocks (ofSimpleGraph G,0) ∧
      (∀ p ∈ q, Valid G p) ∧
      ((q.map defect).sum : ℝ) ≤ 2 * (Gap.LP G - ((n : ℝ) - 1 + q.length)) := by
  refine ⟨runsInPolyTime_of_computableInPolyTime run_time,?_⟩
  intro n G hn hg
  let H := ofSimpleGraph G
  let bs := blocks (H,0)
  have hc : H.IsConnected := (isSimpleConn_ofSimpleGraph hn hg).2.1
  have hr : 0 ∈ H.verts := List.mem_range.mpr (by omega : 0 < n)
  have hb : BlocksOK H 0 bs := isBlocksAlg_blocks.2 H 0 (wf_ofSimpleGraph G) hc hr
  have hh : 2 ≤ Fintype.card (Fin n) := by simpa
  obtain ⟨x,hx,he⟩ := Gap.LP_attained ((Gap.feasible_iff_connected hh).mpr hg)
  have h := charge_sum (G:=G) (w:=weights G x) hb
    (fun b hm => projection hx hb hm) bs (List.Subset.refl _)
  have he' : ((H.verts.erase 0).length : ℝ) = (n : ℝ) - 1 := by
    rw [List.length_erase_of_mem hr,show H.verts.length = n from card_ofSimpleGraph G,
      Nat.cast_sub (by omega),Nat.cast_one]
  rw [(hb.2.1.map (weights G x)).sum_eq,global_cost hx,he,hb.2.2.1.length_eq,he'] at h
  simp only [run,mgraphOfInput_graphInput,program]
  refine ⟨?_,?_,?_⟩
  · simp [List.map_map,Function.comp_def,analyze]
  · intro p hp
    obtain ⟨b,hm,rfl⟩ := List.mem_map.mp hp
    exact certified hb hm
  simp only [List.length_map]
  exact h

end Poly.Block.Reports
