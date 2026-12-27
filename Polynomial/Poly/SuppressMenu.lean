import Poly.SuppressKernel
import Poly.Cubic
import Poly.CutSimple

/-! # Tour construction using the recovered core -/
namespace Poly.Suppress
open GraphicTSP GraphicTSP.MGraph GraphicTSP.PolyTime
open Turing.MultiTapeTM ComputableInPolyTime
open Coupling Coupling.Machine Coupling.Stack Coupling.Stack.Bits Coupling.Physical
open Finset

def ones (G : MGraph) := List.replicate G.edges.length 1
def routes (G : MGraph) := (reduce (G,[])).2

def menu (G : MGraph) : Menu :=
  ones G :: (Source.evaluate (core G [])).cells.map
    (fun z => G.tourOfCover (Bits.read (routes G) z.value))

def best := (fun a : MGraph × Menu => Poly.pick a.1 a.2) ∘ (fun G : MGraph => (id G,menu G))

theorem menu_time : ComputableInPolyTime menu encMGraph encMenu := by
  have h := reduce_time.comp (id'.prod (const []))
  have ho : ComputableInPolyTime ones encMGraph (encList encUnary) := by
    unfold ones
    polytime
  refine cons' ho (mapWithInput (f:=fun G z => G.tourOfCover (Bits.read (routes G) z.value))
    (cells_time (Source.evaluate_time.comp h.fst')) ?_)
  have hr := h.snd'.comp (fst encMGraph (encCell Bits.E))
  exact tourOfCover_polytime.comp ((fst _ _).prod
    (Bits.read_time.comp (hr.prod (value_time (snd _ _)))))

theorem best_time : ComputableInPolyTime best encMGraph (encList encUnary) :=
  Poly.pick_time.comp (id'.prod menu_time)

theorem best_machine : RunsInPolyTime encMGraph (encList encUnary) best :=
  runsInPolyTime_of_computableInPolyTime best_time

variable {G H : MGraph} {r : List ℕ}

theorem all_ones (G : MGraph) (e : G.Edge) : G.mult (ones G) e = 1 := by
  simp [mult,ones,List.getD_eq_getElem?_getD,e.isLt]

theorem by_cycle (hw : G.WF) (hc : G.IsConnected)
    (hd : ∀ v ∈ G.verts, G.deg v = 2) : (best G).sum ≤ G.card := by
  have hd' (v) (hv : v ∈ G.verts) : G.degOf (G.mult (ones G)) v = 2 := by
    rw [← hd v hv]
    simp only [degOf,all_ones,deg,Finset.card_filter]
  have hh : G.IsTour (G.mult (ones G)) := by
    refine ⟨fun i hi => by rw [hd' _ hi]; decide,?_⟩
    simpa only [all_ones,Nat.zero_lt_one,MGraph.IsConnected] using hc
  have ht := sum_degOf hw (G.mult (ones G))
  rw [sum_congr rfl (fun v hv => hd' v (List.mem_toFinset.mp hv)),sum_const,
    List.toFinset_card_of_nodup hw.nodup,smul_eq_mul] at ht
  simp only [size,all_ones,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at ht
  have he : (ones G).sum = G.card := by simp [ones,MGraph.card]; omega
  exact le_trans ((pick_spec hw hc (menu G)).2 _ (List.mem_cons_of_mem _
    (List.mem_filter.mpr ⟨List.mem_cons_self,(isTourB_iff hw _).mpr hh⟩))) he.le

theorem admissible (hw : G.WF) (hc : G.IsConnected) (h : Trace G (H,r))
    (hk : Cut.Kernel H) (z) (hz : z ∈ (Source.evaluate H).cells) :
    G.IsTour (G.mult (G.tourOfCover (Bits.read r z.value))) := by
  have ht := Cut.induction_spec hk
  have hi := (certified ht.bill.sound.1).2.1.width z hz
  apply isTour_tourOfCover_of_even hw hc
  intro v _
  have hh := h.parity _ hi v
  have he : degree H z.value v % 2 = 0 := by
    by_cases hv : v ∈ H.verts
    · rw [degree,ht.rows _ hz v hv]
    rw [degree_external hk.wf _ hv]
  exact Nat.even_iff.mpr (hh.trans he)

end Poly.Suppress
