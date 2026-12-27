import Poly.CoupleDisplay
import Poly.CutKernel

/-! # Internal edges on each retained shore -/
namespace Poly.Coupling.Source
open GraphicTSP Stack Stack.Bits Finset Cut

def amount (l : List (ℕ × ℕ)) (x : List Bool) (f : Cost) (k : ℕ) :=
  ((List.range l.length).map fun i =>
    if bit (k+i) x then f (l.getD i (0,0)).1 (l.getD i (0,0)).2 else 0).sum

theorem amount_append (l r : List (ℕ × ℕ)) (x : List Bool) (f : Cost) :
    amount (l++r) x f 0 = amount l x f 0 + amount r x f l.length := by
  simp only [amount,List.length_append,List.range_add,List.map_append,List.map_map,List.sum_append]
  congr 1
  · apply congrArg List.sum
    apply List.map_congr_left
    intro i hi
    simp [List.getD_eq_getElem?_getD,List.getElem?_append_left (List.mem_range.mp hi)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  simp [List.getD_eq_getElem?_getD,List.getElem?_append_right (Nat.le_add_right l.length i)]

variable {G : MGraph} {x : List Bool} {S : Ids} {b : Bool}

def localBit (G : MGraph) (S : Ids) (b : Bool) (x : List Bool) (i : ℕ) :=
  bit (front G S + (localIds G S b).idxOf i) x

def interior (G : MGraph) (S : Ids) (b : Bool) (x : List Bool) (f : Cost) :=
  ((localIds G S b).map fun i =>
    if localBit G S b x i then f (G.endsN i).1 (G.endsN i).2 else 0).sum

theorem marks_child (G : MGraph) (S : Ids) (b : Bool) (x : List Bool) (f : Cost) :
    marks (child G S b) x f = amount (virtuals G S b) x f 0 + interior G S b x f := by
  have hs : (virtuals G S b).length = front G S := by
    unfold virtuals front
    dsimp only
    split <;> simp
  have hn : (localIds G S b).Nodup := List.nodup_range.filter _
  rw [marks_list]
  rw [show ((Cut.ids (child G S b)).map (fun i => if bit i x then
      f ((child G S b).endsN i).1 ((child G S b).endsN i).2 else 0)).sum =
      amount (virtuals G S b ++ (localIds G S b).map G.endsN) x f 0 by
    simp only [amount,zero_add]; rfl]
  rw [amount_append,hs]
  congr 1
  apply congrArg List.sum
  apply List.ext_getElem
  · simp
  intro i hi _
  have hi' : i < (localIds G S b).length := by simpa using hi
  simp [List.getD_eq_getElem?_getD,hi',localBit,hn.idxOf_getElem i hi']

abbrev Site (G : MGraph) (S : Ids) (b : Bool) := ↥(Uset G S b)

def edgeIds (G : MGraph) (S : Ids) (b : Bool) (x : List Bool) :=
  ((localIds G S b).toFinset.filter fun i => localBit G S b x i = true)

theorem has_ends (h : G.WF) {i : ℕ} (hi : i ∈ edgeIds G S b x) :
    (G.endsN i).1 ∈ Uset G S b ∧ (G.endsN i).2 ∈ Uset G S b := by
  have he := kept_ok (G:=G) (S:=S) (b:=b) h (List.mem_map.mpr
    ⟨i,List.mem_toFinset.mp (mem_filter.mp hi).1,rfl⟩)
  exact ⟨he.1,he.2.1⟩

def shore (h : G.WF) (S : Ids) (b : Bool) (x : List Bool) :
    Multi (Site G S b) ↥(edgeIds G S b x) where
  a i := ⟨(G.endsN i).1,(has_ends h i.property).1⟩
  b i := ⟨(G.endsN i).2,(has_ends h i.property).2⟩

theorem total_shore (h : G.WF) (S : Ids) (b : Bool) (x : List Bool) (f : Cost) :
    total (shore h S b x) Subtype.val f = interior G S b x f := by
  let g := fun i => f (G.endsN i).1 (G.endsN i).2
  have hn : (localIds G S b).Nodup := List.nodup_range.filter _
  change ∑ e : ↥(edgeIds G S b x), g e.val = _
  rw [Finset.sum_coe_sort,edgeIds,Finset.sum_filter,List.sum_toFinset _ hn]
  rfl

end Poly.Coupling.Source
