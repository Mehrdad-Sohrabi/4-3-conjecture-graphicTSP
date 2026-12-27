import Poly.MatchCompile
import Poly.MatchPickSpec

/-! # Relating raw and typed column orders -/
namespace Poly.Matching.Compiler
open GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Complexity Poly.Face Poly.Face.Raw Batch
open Graph Finset
variable {G : MGraph} (hG : G.WF) (r s t : Vertex G)

abbrev Col (G : MGraph) := Linear.Cols (Vertex G) (Labels G)

def tag : Labels G → Key
  | .inl e => (true,false,e.val)
  | .inr v => (true,true,v.val)

def key : Col G → Key
  | .inl v => virt v.val
  | .inr e => tag e

theorem key_inj : Function.Injective (key (G:=G)) := by
  rintro (v|(e|v)) (w|(f|w)) h <;> simp [key,virt,tag] at h ⊢ <;>
    first | assumption | exact Fin.ext h

theorem entry_eq (i j : Col G) : Linear.entry i j = (ind (key i) (key j) : ℚ) := by
  simp [Linear.entry,ind,key_inj.eq_iff]

theorem vertex_enum {A : Type} (f : ℕ → A) :
    enum (vertexIndex hG) (fun v => f v.val) = G.verts.map f := by
  apply List.ext_getElem
  · simp [enum,vertexIndex]
  intro i hi hi'
  rw [List.getElem_map]
  simp only [enum,List.getElem_ofFn]
  rfl

theorem tags_eq : tags G = enum (labelIndex hG) tag := by
  rw [labelIndex,sum_enum]
  unfold tags
  congr 1
  · exact tabulate _
  exact (vertex_enum hG (fun v => (true,true,v))).symm

theorem names_eq : names G = enum (colIndex hG) key := by
  rw [colIndex,sum_enum,names,tags_eq hG,← vertex_enum hG]
  rfl

theorem slots (v : Vertex G) :
    G.verts.idxOf v.val = ((vertexIndex hG).atIndex.symm v).val := by
  obtain ⟨i,rfl⟩ := (vertexIndex hG).atIndex.surjective v
  rw [Equiv.symm_apply_apply]
  change G.verts.idxOf (G.verts.get i) = i.val
  exact List.get_idxOf hG.nodup i

theorem coord_eq (v : Vertex G) :
    coord hG v = G.verts.idxOf v.val := by
  rw [slots hG]
  change (finSumFinEquiv (Sum.inl ((vertexIndex hG).atIndex.symm v) :
    Fin (vertexIndex hG).size ⊕ Fin (labelIndex hG).size)).val = _
  simp

theorem link_eq (e : Labels G) :
    link G r.val (tag e) =
      ((Cuts.leftEnd (left hG) e).val,(Cuts.rightEnd (right hG) r e).val) := by
  cases e with
  | inl e => simp [link,tag,Cuts.leftEnd,Cuts.rightEnd,left,right,MGraph.endsN,MGraph.ends,List.getD]
  | inr v => rfl

theorem enum_bit {A : Type} (f : Bool → A) : enum Index.bit f = both f := by
  simp [enum,Index.bit,List.ofFn_succ,both]
  exact ⟨rfl,rfl⟩

end Poly.Matching.Compiler
