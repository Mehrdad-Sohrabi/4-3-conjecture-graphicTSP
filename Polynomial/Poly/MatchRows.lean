import Poly.MatchKeys

/-! # Every compiled inequality agrees coefficient by coefficient -/
namespace Poly.Matching.Compiler
open GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Complexity Poly.Face Poly.Face.Raw Batch
open Graph Finset
variable {G : MGraph} (hG : G.WF) (r s t : Vertex G)

def rowData (hG : G.WF) (y : (Col G → ℤ) × ℤ) : LinearInequality :=
  ⟨coeffs (colIndex hG).atIndex y.1,y.2⟩

theorem as_map (f : Key → ℤ) :
    (names G).map f = coeffs (colIndex hG).atIndex (fun j => f (key j)) := by
  rw [names_eq hG]
  simp only [coeffs,enum,List.map_ofFn]
  rfl

theorem row_eq (p : Point (Col G)) (f : Key → ℤ) (b : ℤ)
    (hf : ∀ j, p.r j = f (key j)) (hb : p.mass = b) :
    rowData hG (Linear.integerRow p) = ⟨(names G).map f,b⟩ := by
  have hd : denom p = 1 := by simp [denom,hb,hf]
  rw [as_map hG f]
  simp [rowData,Linear.integerRow,Linear.integral,hd,hb,hf]

def query (hG : G.WF) (r s t : Vertex G) :=
  Linear.matrix (Cuts.leftEnd (left hG)) (Cuts.rightEnd (right hG) r)
    (Cuts.perturbed (Vertex G) (⟨fun _ : G.Edge => 0,0⟩)) s t

def realRow (hG : G.WF) (r s t : Vertex G)
    (i : Linear.Rows (Labels G) ⊕ Col G × Bool) :=
  rowData hG (Linear.integerMatrix (query hG r s t) i)

theorem terminal_eq (b : Bool) : realRow hG r s t (.inl (.inl b)) =
    terminal (names G) s.val t.val b := by
  have neg (i j : Key) : -(ind i j : ℚ) = (↑(if i = j then -1 else 0 : ℤ) : ℚ) := by
    by_cases h : i = j <;> norm_num [ind,h]
  cases b <;> simp only [terminal,Bool.false_eq_true,↓reduceIte,singleRow]
  · apply row_eq
    · intro j
      change -Linear.entry (.inl s : Col G) j = _
      rw [entry_eq]
      exact neg (virt s.val) (key j)
    · simp [query,Linear.matrix]
  apply row_eq
  · intro j
    exact entry_eq (.inl t) j
  simp [query,Linear.matrix]

theorem band_eq (e : Labels G) (b : Bool) :
    realRow hG r s t (.inl (.inr (e,b))) = band G r.val (tag e) b := by
  simp only [band,link_eq hG]
  cases b <;> simp only [Bool.false_eq_true,↓reduceIte,directed]
  all_goals
    apply row_eq
    · intro j
      simp [query,Linear.matrix,entry_eq,key]
    · simp [query,Linear.matrix]

theorem box_eq (i : Col G) (b : Bool) :
    realRow hG r s t (.inr (i,b)) = box (names G) (key i) b := by
  cases b <;> simp only [box,Bool.false_eq_true,↓reduceIte,singleRow,as_map hG,
    realRow,rowData,Linear.integerMatrix,key_inj.eq_iff]
  all_goals simp [eq_comm]

theorem system_eq :
    system G r.val s.val t.val =
      (LPData hG (⟨fun _ => 0,0⟩) r s t).1 := by
  refine Prod.ext rfl ?_
  change _ = enum ((rowIndex hG).either ((colIndex hG).pair Index.bit)) (realRow hG r s t)
  rw [sum_enum,rowIndex,sum_enum,pair_enum,pair_enum]
  simp only [enum_bit,terminal_eq,band_eq,box_eq,system,collect_flat,
    names_eq hG,tags_eq hG]
  rw [enum_map (labelIndex hG) tag,enum_map (colIndex hG) key]
  simp only [List.flatMap_map]

end Poly.Matching.Compiler
