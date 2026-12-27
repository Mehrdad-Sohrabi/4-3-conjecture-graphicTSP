import Poly.OuterValid

/-! # Reading uniform hub omissions directly from the computed bit vectors

A hub may be described either by its vertex name or by an ordered triple
of incident edge positions. Distinct parallel labels are supported.
-/
namespace Poly.Outer
open GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Finset Poly.Coupling Poly.Coupling.Stack Poly.Coupling.Stack.Bits Poly.Kernel
variable {G : MGraph} {v a b c : ℕ} {p : Law Bits.Vector}

def twoPositions (G : MGraph) (v : ℕ) :=
  ((G.edgesAtN v).getD 0 0,(G.edgesAtN v).getD 1 0)

def missing (G : MGraph) (v : ℕ) (x : Bits.Vector) := omission (twoPositions G v) x

theorem twoPositions_time :
    ComputableInPolyTime (fun z : MGraph × ℕ => twoPositions z.1 z.2)
      (encPair encMGraph encUnary) (encPair encUnary encUnary) := by
  unfold twoPositions
  polytime

theorem missing_time :
    ComputableInPolyTime (fun z : (MGraph × ℕ) × Bits.Vector => missing z.1.1 z.1.2 z.2)
      (encPair (encPair encMGraph encUnary) E) encThree :=
  omission_time.comp ((twoPositions_time.comp (fst _ _)).prod (snd _ _))

theorem selected_list (G : MGraph) (v : ℕ) (x : Bits.Vector) :
    G.degOf (G.ind (G.bits x)) v =
      ((G.edgesAtN v).filter (fun i => bit i x)).length := by
  rw [TJoin.degOf_ind_eq_card,← List.toFinset_card_of_nodup
    ((G.nodup_edgesAtN v).filter _),← card_map Fin.valEmbedding]
  apply congrArg Finset.card
  ext i
  simp only [List.mem_toFinset,List.mem_filter,mem_map,mem_filter,mem_univ,true_and,
    Fin.valEmbedding_apply]
  constructor
  · rintro ⟨e,he,rfl⟩
    rw [MGraph.val_mem_edgesAtN_iff]
    simpa only [bit,MGraph.bits,and_comm] using he
  rintro ⟨hi,hb⟩
  let e : G.Edge := ⟨i,MGraph.lt_of_mem_edgesAtN hi⟩
  refine ⟨e,?_,rfl⟩
  have ht : G.Incident e v := MGraph.val_mem_edgesAtN_iff.mp hi
  have he : G.bits x e := hb
  tauto

def Triple (G : MGraph) (v a b c : ℕ) : Prop :=
  (G.edgesAtN v).Perm [a,b,c]

theorem hub_rule (hh : Triple G v a b c)
    (hs : ∀ z ∈ p.cells, G.degOf (G.ind (G.bits z.value)) v = 2) :
    Hub p G.edges.length [a,b,c] (omission (a,b)) := by
  have hm (j) (hj : j ∈ [a,b,c]) : j < G.edges.length :=
    MGraph.lt_of_mem_edgesAtN (hh.mem_iff.mpr hj)
  refine ⟨⟨![a,b,c],rfl,fun i => hm _ (by fin_cases i <;> simp)⟩,?_⟩
  intro z hz
  have ht := hs z hz
  rw [selected_list,(hh.filter (fun i => bit i z.value)).length_eq] at ht
  change [bit a z.value,bit b z.value,bit c z.value] = _
  cases ha : bit a z.value <;> cases hb : bit b z.value <;> cases hc : bit c z.value <;>
    simp [ha,hb,hc,omission] at ht ⊢ <;> decide

theorem triple_hub (h : Spec G p) (hh : Triple G v a b c) :
    Hub p G.edges.length [a,b,c] (omission (a,b)) := by
  have hd : G.deg v = 3 := (G.degN_eq v).symm.trans hh.length_eq
  exact hub_rule hh fun z hz => h.marked z hz v hd

theorem hub (h : Spec G p) (hd : G.deg v = 3) :
    Hub p G.edges.length (G.edgesAtN v) (missing G v) := by
  have hl : (G.edgesAtN v).length = 3 := (G.degN_eq v).trans hd
  obtain ⟨i,j,k,he⟩ := List.length_eq_three.mp hl
  have hh : Triple G v i j k := by rw [Triple,he]
  rw [he,show missing G v = omission (i,j) by unfold missing twoPositions;rw [he];rfl]
  exact triple_hub h hh

theorem omitted (h : Spec G p) (hd : G.deg v = 3) (i : Fin 3) :
    p.prob (missing G v) i = 1 / 3 :=
  omitted_prob h.bitLaw.valid _ ((hub h hd).prob h.bitLaw i)

end Poly.Outer
