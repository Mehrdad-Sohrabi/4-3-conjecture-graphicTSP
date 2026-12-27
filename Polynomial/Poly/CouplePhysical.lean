import Poly.CoupleWitness
import Poly.CoupleGlue
import GraphicTSP.Found.Graph.EvenCover

/-!
# Actual witnesses from the surviving singles

Apply the BSS union-find scan to the surviving edge flags and double the
edges of the resulting quotient tree. The same code applies to open
solutions. The argument for connectivity below is the connectivity part
of BSS's `MGraph.isTour_tourOfCover_of_even`, which needs no parity promise.
-/

namespace Poly.Coupling.Physical
open GraphicTSP GraphicTSP.MGraph

abbrev Flags (σ : Type) := σ × List Bool
abbrev Witness (σ : Type) := σ × List ℕ

variable {σ : Type} {G : MGraph}

def build (G : MGraph) (x : Flags σ) : Witness σ := (x.1,G.tourOfCover x.2)
def cost (w : Witness σ) := w.2.sum

def Accept (G : MGraph) (T : σ → ℕ → ℕ) (w : Witness σ) :=
  G.ConnectedBy (fun e => 0 < G.mult w.2 e) ∧
  (∀ v ∈ G.verts, G.degOf (G.mult w.2) v % 2 = T w.1 v % 2) ∧
  (∀ e, G.mult w.2 e ≤ 2) ∧
  G.size (G.mult w.2) = cost w

def Pattern (G : MGraph) (T : σ → ℕ → ℕ) (x : Flags σ) :=
  ∀ v ∈ G.verts, G.degOf (G.ind (G.bits x.2)) v % 2 = T x.1 v % 2

theorem connected (hG : G.WF) (hc : G.IsConnected) (F : List Bool) :
    G.ConnectedBy (fun e => 0 < G.mult (G.tourOfCover F) e) := by
  intro u hu v hv
  have hK : ∀ w ∈ G.verts.toFinset, w ∈ (G.coverLabels F).map Prod.fst := by simp
  have hps : ∀ p ∈ G.edges, p.1 ∈ G.verts.toFinset ∧ p.2 ∈ G.verts.toFinset :=
    fun p hp => ⟨List.mem_toFinset.2 (hG.2 p hp).1, List.mem_toFinset.2 (hG.2 p hp).2.1⟩
  refine eqvGen_of_label_eq_mergeScan (R := fun x y => ∃ e, 0 < G.mult (G.tourOfCover F) e ∧
    G.ends e = (x, y)) hK hps ?_ ?_ u (List.mem_toFinset.2 hu) v (List.mem_toFinset.2 hv)
    (label_eq_label_joinScan hG hc F hu hv)
  · intro x hx y hy hxy
    rw [List.mem_toFinset] at hx hy
    exact ((label_coverLabels_eq_iff hG hx hy).1 hxy).mono fun e he => by
      rw [mult_tourOfCover]
      simp only [Pi.add_apply,ind,he,ite_true]
      omega
  intro i hi hflag
  refine ⟨⟨i,hi⟩,?_,rfl⟩
  rw [mult_tourOfCover]
  have : G.bits (G.joinFlags F) ⟨i,hi⟩ = true := hflag
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,ind,this,ite_true]
  omega

theorem build_size (G : MGraph) (x : Flags σ) :
    G.size (G.mult (build G x).2) = cost (build G x) := by
  have h : (build G x).2.length = G.edges.length := by simp [build,tourOfCover]
  have he : List.ofFn (G.mult (build G x).2) = (build G x).2 := by
    refine List.ext_getElem (by simp [h]) fun i _ hi => ?_
    rw [List.getElem_ofFn]
    simp [mult,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
  have := congrArg List.sum he
  rw [List.sum_ofFn] at this
  exact this

theorem accept (hG : G.WF) (hc : G.IsConnected)
    {T : σ → ℕ → ℕ} {x : Flags σ} (ht : Pattern G T x) :
    Accept G T (build G x) := by
  refine ⟨connected hG hc _,?_,tourOfCover_le_two hG _,build_size G x⟩
  intro v hv
  specialize ht v hv
  simp only [build,mult_tourOfCover,degOf_add,degOf_smul]
  omega

theorem keeps_bits (G : MGraph) (x : Flags σ) :
    G.oddPart (G.mult (build G x).2) = G.bits x.2 := by
  funext e
  simp only [build,oddPart,mult_tourOfCover,Pi.add_apply,Pi.smul_apply,smul_eq_mul,ind]
  cases G.bits x.2 e <;> cases G.bits (G.joinFlags x.2) e <;> rfl

theorem cost_formula (hG : G.WF) (hc : G.IsConnected) (hn : 1 ≤ G.card) (x : Flags σ) :
    cost (build G x) + 2 =
      G.size (G.ind (G.bits x.2)) + 2 * G.numClasses (G.bits x.2) := by
  rw [← build_size]
  exact size_tourOfCover_add_two hG hc hn _

variable {p : Law (Flags σ)} {T : σ → ℕ → ℕ}

theorem witness_accepted (hG : G.WF) (hc : G.IsConnected)
    (ht : ∀ z ∈ p.cells, Pattern G T z.value) {w : Witness σ}
    (hw : fromRows (p.map (build G)).cells w) : Accept G T w := by
  obtain ⟨z,hz,rfl⟩ := hw
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
  exact accept hG hc (ht x hx)

theorem retains (G : MGraph) (p : Law (Flags σ)) (e : G.Edge) :
    (p.map (build G)).prob (fun w => G.oddPart (G.mult w.2) e) true =
      p.prob (fun x => G.bits x.2 e) true := by
  simp only [Law.prob_mean,Law.mean_map,keeps_bits]

end Poly.Coupling.Physical
