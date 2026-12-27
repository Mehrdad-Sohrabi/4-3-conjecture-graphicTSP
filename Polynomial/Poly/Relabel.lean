import Poly.Budget
import Poly.TrimExact

/-! Convert a block call to binary graph input with consecutive local
vertex labels. The local label of a vertex is its position in the block
vertex list. The test uses exactly the listed original edge indices. -/
namespace Poly.Block
open GraphicTSP GraphicTSP.Input GraphicTSP.PolyTime
open Turing.MultiTapeTM ComputableInPolyTime

def edgeBit (p : Call) (i j : ℕ) : Bool :=
  let a := p.2.2.1.getD i 0
  let b := p.2.2.1.getD j 0
  p.2.2.2.any fun e => p.1.endsN e == (a,b) || p.1.endsN e == (b,a)

def relabel (p : Call) : GraphInput :=
  (p.2.2.1.length,(pairsBelow p.2.2.1.length).map fun e => edgeBit p e.1 e.2)

def localCover (p : Call) : Trim.Record := Trim.coverData (relabel p)

theorem relabel_time : ComputableInPolyTime relabel encCall encGraphInput := by
  have hl : ComputableInPolyTime (fun p : Call => p.2.2.1.length) encCall encUnary := by
    unfold encCall encEntry; polytime
  rw [encGraphInput_eq]
  refine (unary_to_binary.comp hl).prod ((bits_encList_polyTime encBool).2.comp ?_)
  apply mapWithInput (pairsBelow_polytime.comp hl)
  unfold edgeBit encCall encEntry MGraph.endsN
  dsimp only
  polytime

theorem localCover_time : ComputableInPolyTime localCover encCall Trim.ERecord :=
  Trim.data_time.comp relabel_time

theorem localCover_machine : RunsInPolyTime encCall Trim.ERecord localCover :=
  runsInPolyTime_of_computableInPolyTime localCover_time

namespace Chart
noncomputable section
variable {n : ℕ} {G : SimpleGraph (Fin n)} {b : Entry} (L : Chart G b)

/-- A bijection whose forward direction is direct lookup in the block's
vertex list. -/
def namesAt (L : Chart G b) : Fin b.2.1.length ≃ Verts b :=
  Equiv.ofBijective
    (fun i => ⟨b.2.1.get i,List.mem_toFinset.mpr (List.get_mem _ _)⟩) (by
      constructor
      · intro i j h
        exact L.nodup.get_inj_iff.mp (congrArg Subtype.val h)
      intro v
      obtain ⟨i,hi⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp v.property)
      exact ⟨i,Subtype.ext hi⟩)

def labelled := L.host.comap L.namesAt

theorem namesAt_val (i : Fin b.2.1.length) :
    (L.namesAt i).val = b.2.1.get i := rfl

theorem get_name (i : Fin b.2.1.length) :
    b.2.1.getD i.val 0 = (L.namesAt i).val := by
  rw [List.getD_eq_getElem _ _ i.isLt]
  rfl

theorem labels_mem (i : Fin b.2.1.length) : (L.namesAt i).val ∈ b.2.1 :=
  List.mem_toFinset.mp (L.namesAt i).property

theorem labels_inj {i j : Fin b.2.1.length} (h : (L.namesAt i).val = (L.namesAt j).val) :
    i = j := L.namesAt.injective (Subtype.ext h)

theorem edgeBit_iff (i j : Fin b.2.1.length) :
    edgeBit (ofSimpleGraph G,b) i.val j.val = true ↔ L.labelled.Adj i j := by
  simp only [edgeBit,L.get_name,List.any_eq_true,Bool.or_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨k,hk,h⟩
    let e : Indices b := ⟨k,List.mem_toFinset.mpr hk⟩
    refine ⟨e,?_⟩
    rcases h with h|h
    · exact Or.inl ⟨Subtype.ext (congrArg Prod.fst h),Subtype.ext (congrArg Prod.snd h)⟩
    exact Or.inr ⟨Subtype.ext (congrArg Prod.fst h),Subtype.ext (congrArg Prod.snd h)⟩
  rintro ⟨e,h⟩
  refine ⟨e.val,List.mem_toFinset.mp e.property,?_⟩
  rcases h with ⟨h,k⟩|⟨h,k⟩
  · exact Or.inl (Prod.ext (congrArg Subtype.val h) (congrArg Subtype.val k))
  exact Or.inr (Prod.ext (congrArg Subtype.val h) (congrArg Subtype.val k))

theorem relabel_eq : relabel (ofSimpleGraph G,b) = graphInput L.labelled := by
  classical
  simp only [relabel,graphInput,adjBits_eq_map,pairsBelow_eq_map,List.map_map,Function.comp_def]
  congr 1
  exact congrArg (fun f => (finPairs b.2.1.length).map f)
    (funext fun e => Bool.eq_iff_iff.mpr ((L.edgeBit_iff _ _).trans decide_eq_true_iff.symm))

end
end Chart
end Poly.Block
