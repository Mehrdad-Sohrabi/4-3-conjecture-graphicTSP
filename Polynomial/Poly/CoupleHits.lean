import Poly.CoupleGather
import Poly.CouplePipeline

/-! # The front of a child selects zero or two original crossing labels -/
namespace Poly.Coupling.Source
open GraphicTSP Stack Stack.Bits Finset Cut

variable {G : MGraph} {x y : List Bool} {S : Ids} {b : Bool}

def hits (G : MGraph) (S : Ids) (x : List Bool) :=
  (cuts G S).filter (seam G S x)

theorem hits_eq (he : Bits.read (wire G S).1.2 x = Bits.read (wire G S).2 y) :
    hits G S x = hits G S y := by
  apply List.filter_congr
  intro i hi
  have hh : (if pair G S then 0 else (cuts G S).idxOf i) < front G S := by
    unfold front
    split
    · exact Nat.zero_lt_one
    exact List.idxOf_lt_length_of_mem hi
  have hl := List.map_inj_left.mp he _ (List.mem_range.mpr hh)
  exact hl

theorem hits_pair (h : pair G S) (x : List Bool) :
    hits G S x = if bit 0 x then cuts G S else [] := by
  cases he : bit 0 x <;> simp [hits,seam,h,he]

theorem join_hits (G : MGraph) (S : Ids) (x : List Bool) (f : Cost) :
    joining G S x f = ((hits G S x).map fun i => f (pin G S true i) (pin G S false i)).sum := by
  rw [hits,chunks]
  rfl

theorem hub_marks (hn : ¬ pair G S) (b : Bool) (x : List Bool) (f : Cost) :
    amount (virtuals G S b) x f 0 =
      ((hits G S x).map fun i => f (pin G S b i) (Cut.hub G S b)).sum := by
  have hd : (cuts G S).Nodup := List.nodup_range.filter _
  rw [hits,chunks]
  simp only [virtuals,hn,amount,zero_add]
  apply congrArg List.sum
  apply List.ext_getElem
  · simp
  intro i hi _
  have hi' : i < (cuts G S).length := by simpa using hi
  simp [List.getD_eq_getElem?_getD,hi',seam,hd.idxOf_getElem i hi',hn]

theorem hits_size (hs : Split G S) (hn : ¬ pair G S)
    (hx : Bits.read (List.range (front G S)) x = pairBits (omission (0,1) x)) :
    (hits G S x).length = 2 := by
  have ht : (cuts G S).length = 3 := by
    simp only [Split,good,decide_eq_true_eq] at hs
    simp only [pair,beq_iff_eq] at hn
    omega
  have he : ((cuts G S).map (seam G S x)) = pairBits (omission (0,1) x) := by
    have hd : (cuts G S).Nodup := List.nodup_range.filter _
    rw [← hx]
    apply List.ext_getElem
    · simp [front,hn,Bits.read]
    intro i hi _
    have hi' : i < (cuts G S).length := by simpa using hi
    simp [Bits.read,front,hn,seam,hd.idxOf_getElem i hi',bit]
  have hh := congrArg (List.count true) he
  rw [List.count_eq_countP,List.countP_map] at hh
  have hp (i : Fin 3) : (pairBits i).count true = 2 := by fin_cases i <;> decide
  simpa [hits,List.countP_eq_length_filter,hp,Function.comp_def] using hh

end Poly.Coupling.Source
