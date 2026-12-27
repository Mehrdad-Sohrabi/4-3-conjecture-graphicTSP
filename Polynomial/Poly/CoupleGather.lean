import Poly.CoupleShore

/-! # The parent gathers precisely the retained and the crossing labels -/
namespace Poly.Coupling.Source
open GraphicTSP Stack Stack.Bits Finset Cut

variable {G : MGraph} {x y : List Bool} {S : Ids} {b : Bool}

def seam (G : MGraph) (S : Ids) (x : List Bool) (i : ℕ) :=
  bit (if pair G S then 0 else (cuts G S).idxOf i) x

def joining (G : MGraph) (S : Ids) (x : List Bool) (f : Cost) :=
  ((cuts G S).map fun i =>
    if seam G S x i then f (pin G S true i) (pin G S false i) else 0).sum

def blend (G : MGraph) (S : Ids) (x y : List Bool) :=
  (op (wire G S)).splice (x,y)

theorem blend_bit {i : ℕ} (hi : i ∈ ids G) (S : Ids) (x y : List Bool) :
    bit i (blend G S x y) = bit (source G S i) (x++y) := by
  have hi' := List.mem_range.mp hi
  unfold bit blend op wire Bits.read ids
  simp [List.getD_eq_getElem?_getD,hi']

theorem seam_bit {i : ℕ} (hi : i ∈ cuts G S) (hl : x.length = (child G S true).edges.length) :
    bit i (blend G S x y) = seam G S x i := by
  obtain ⟨hu,hc⟩ := List.mem_filter.mp hi
  have he : (if pair G S then 0 else (cuts G S).idxOf i) < x.length := by
    have := List.idxOf_lt_length_of_mem hi
    rw [hl,child_edges,front]
    split <;> omega
  rw [blend_bit hu,source,ite_eq_left hc]
  simp only [bit,List.getD_eq_getElem?_getD,List.getElem?_append_left he,seam]

theorem shore_bit {i : ℕ} (hi : i ∈ localIds G S b)
    (hl : x.length = (child G S true).edges.length) :
    bit i (blend G S x y) = localBit G S b (if b then x else y) i := by
  have hh := List.idxOf_lt_length_of_mem hi
  obtain ⟨hu,hc⟩ := List.mem_filter.mp hi
  simp only [Bool.and_eq_true,beq_iff_eq] at hc
  have he : front G S + (localIds G S true).idxOf i < x.length ∨ b = false := by
    rw [hl,child_edges]
    cases b <;> simp_all
  rw [blend_bit hu,source,cross,hc.1,hc.2]
  cases b
  · simp [localBit,bit,List.getD_eq_getElem?_getD,← hl,
      List.getElem?_append_right (Nat.le_add_right x.length _)]
  have he' := he.resolve_right (by decide)
  simp [localBit,bit,List.getD_eq_getElem?_getD,List.getElem?_append_left he']

theorem chunks (L : List ℕ) (p : ℕ → Bool) (g : ℕ → ℕ) :
    ((L.filter p).map g).sum = (L.map fun i => if p i then g i else 0).sum := by
  induction L with
  | nil => rfl
  | cons i L ih => by_cases h : p i <;> simp [h,ih]

theorem marks_parent (hl : x.length = (child G S true).edges.length)
    (y : List Bool) (f : Cost) (hf : ∀ i j, f i j = f j i) :
    marks G (blend G S x y) f =
      joining G S x f + (interior G S true x f + interior G S false y f) := by
  rw [marks_list]
  let q (i : ℕ) := if bit i (blend G S x y) then f (G.endsN i).1 (G.endsN i).2 else 0
  have hj : joining G S x f = ((cuts G S).map q).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro i hi
    unfold q
    rw [seam_bit hi hl]
    unfold pin
    cases hu : S.contains (G.endsN i).1 <;> simp [hf]
  have hi (b : Bool) :
      interior G S b (if b then x else y) f = ((localIds G S b).map q).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro i h
    unfold q
    rw [shore_bit h hl]
  have ht := hi true
  have hs := hi false
  simp only [ite_true,Bool.false_eq_true,ite_false] at ht hs
  rw [hj,ht,hs]
  simp only [cuts,localIds,chunks,← List.sum_map_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  change q i = _
  unfold cross
  cases S.contains (G.endsN i).1 <;> cases S.contains (G.endsN i).2 <;> simp

end Poly.Coupling.Source
