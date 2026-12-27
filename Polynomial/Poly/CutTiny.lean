import Poly.CutTree
import Poly.CoupleCut
/-! # Triple-edge leaves with the actual graph cycle count -/
namespace Poly.Cut
open GraphicTSP GraphicTSP.MGraph Finset Poly.Coupling Poly.Coupling.Source
open Poly.Coupling.Stack Poly.Coupling.Stack.Bits
variable {G : MGraph} {S : Ids} {n : ℕ}

def DegreeTwo (G : MGraph) (x : List Bool) :=
  ∀ v ∈ G.verts, G.degOf (G.ind (G.bits x)) v = 2

def uses (n : ℕ) (x : List Bool) : ℕ :=
  ∑ i : Fin n, if x.getD i.val false then 1 else 0

theorem tiny (h : Kernel G) (hn : G.card = 2) {z : Cell (List Bool)} (hz : z ∈ Bits.triple.cells) :
    DegreeTwo G z.value ∧ cycles G z.value = 1 := by
  have hd : G.edges.length = 3 := by have := h.edges; omega
  have hu : uses G.edges.length z.value = 2 := by
    rw [hd]
    simp only [Bits.triple,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl <;> decide
  have hi (v : ℕ) (hv : v ∈ G.verts) (e : G.Edge) : G.Incident e v := by
    have he : (univ.filter fun i : G.Edge => G.Incident i v) = univ := by
      apply eq_of_subset_of_card_le (subset_univ _)
      rw [card_univ,Fintype.card_fin]
      exact hd.le.trans (h.cubic v hv).ge
    exact (mem_filter.mp (show e ∈ univ.filter (fun i => G.Incident i v) from
      he.symm ▸ mem_univ e)).2
  constructor
  · intro v hv
    simp only [degOf,hi v hv,ite_true]
    exact hu
  have he : ∃ e : G.Edge, G.bits z.value e = true := by
    by_contra! hh
    have hzero : uses G.edges.length z.value = 0 :=
      sum_eq_zero fun i _ => ite_eq_right (fun h => by
        have := hh i; change G.bits z.value i = true at h; contradiction)
    omega
  obtain ⟨e,he⟩ := he
  have hel := MGraph.linked_ends (G:=G) (S:=fun i => G.bits z.value i = true) he
  have hh := (classOf_eq_classOf_iff (h.wf.snd_mem e)).mpr hel
  have hv : G.verts.toFinset = {(G.ends e).1,(G.ends e).2} := by
    symm
    apply eq_of_subset_of_card_le
    · intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · exact List.mem_toFinset.mpr (h.wf.fst_mem _)
      obtain rfl := mem_singleton.mp hi
      exact List.mem_toFinset.mpr (h.wf.snd_mem _)
    rw [card_pair (h.wf.fst_ne_snd e),List.toFinset_card_of_nodup h.wf.nodup]
    exact hn.le
  rw [Source.cycles,numClasses,hv]
  simp [hh]

theorem tiny_bill (h : Kernel G) (hn : G.card = 2) :
    Charged (render [(none,none)]) G.edges.length G.card (cycles G) 0 := by
  have hd : G.edges.length = 3 := by have := h.edges;omega
  rw [hd,hn]
  refine Charged.leaf Bits.triple triple_law ?_
  have he : Bits.triple.mean (fun x => (cycles G x : ℚ)) = 1 := by
    rw [← triple_law.valid.mean_const 1]
    exact Law.mean_congr _ fun z hz => by simp [(tiny h hn hz).2]
  rw [potential,he]
  norm_num

end Poly.Cut
