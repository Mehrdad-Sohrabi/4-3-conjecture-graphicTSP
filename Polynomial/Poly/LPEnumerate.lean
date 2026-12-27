import Poly.LPSelection
import GraphicTSP.Found.Input.PolyTime

namespace Poly.Face.Raw
open Turing.MultiTapeTM ComputableInPolyTime GraphicTSP GraphicTSP.PolyTime
open Cslib.Complexity
variable {I J A B : Type}

def enum (a : Index I) (f : I → A) : List A := List.ofFn (fun k => f (a.atIndex k))
def collect (a : Index I) (f : I → List A) : List A := (enum a f).flatten

theorem pair_enum (a : Index I) (b : Index J) (f : I × J → A) :
    enum (a.pair b) f = collect a (fun i => enum b (fun j => f (i,j))) := by
  simp only [enum,collect,Index.pair,List.ofFn_mul]
  congr 1
  refine congrArg List.ofFn (funext fun i => ?_)
  refine congrArg List.ofFn (funext fun j => ?_)
  have he : (⟨i.val * b.size + j.val, by nlinarith [i.isLt,j.isLt]⟩ : Fin (a.size*b.size)) =
      finProdFinEquiv (i,j) := by ext; simp [finProdFinEquiv]; ring
  rw [he]
  change f ((Equiv.prodCongr a.atIndex b.atIndex) ((finProdFinEquiv (m:=a.size) (n:=b.size)).symm (finProdFinEquiv (i,j)))) = _
  rw [Equiv.symm_apply_apply]; rfl

theorem sum_enum (a : Index I) (b : Index J) (f : I ⊕ J → A) :
    enum (a.either b) f = enum a (fun i => f (.inl i)) ++ enum b (fun j => f (.inr j)) := by
  simp only [enum,Index.either,List.ofFn_add]
  congr 1
  · refine congrArg List.ofFn (funext fun i => ?_)
    change f ((Equiv.sumCongr a.atIndex b.atIndex) (finSumFinEquiv.symm (Fin.castAdd b.size i))) = _
    rw [finSumFinEquiv_symm_apply_castAdd]; rfl
  · refine congrArg List.ofFn (funext fun i => ?_)
    change f ((Equiv.sumCongr a.atIndex b.atIndex) (finSumFinEquiv.symm (Fin.natAdd a.size i))) = _
    rw [finSumFinEquiv_symm_apply_natAdd]; rfl

theorem collect_flat (a : Index I) (f : I → List A) :
    collect a f = (enum a id).flatMap f := by
  simp [collect,enum,List.flatMap_def,List.map_ofFn,Function.comp_def]

theorem enum_map (a : Index I) (f : I → A) : enum a f = (enum a id).map f := by
  simp [enum,List.map_ofFn,Function.comp_def]

theorem pair_collect (a : Index I) (b : Index J) (f : I × J → List A) :
    collect (a.pair b) f = collect a (fun i => collect b (fun j => f (i,j))) := by
  unfold collect
  rw [pair_enum]
  simp only [collect,enum,List.flatten_flatten,List.map_ofFn]
  rfl

def each (n : ℕ) (f : ℕ → A) := (List.range n).map f
def many (n : ℕ) (f : ℕ → List A) := (List.range n).flatMap f

theorem fin_each (n : ℕ) (f : ℕ → A) :
    each n f = enum (Index.fin n) (fun i => f i.val) := by
  apply List.ext_getElem
  · simp [each,enum]; rfl
  intro i h h'
  simp [each,enum,Index.fin]; rfl

theorem fin_many (n : ℕ) (f : ℕ → List A) :
    many n f = collect (Index.fin n) (fun i => f i.val) := by
  rw [many,List.flatMap_def]
  exact congrArg List.flatten (fin_each n f)

variable {e : A ↪ List Bool} {e' : B ↪ List Bool}

@[fun_prop] theorem each_time {n : A → ℕ} {f : A → ℕ → B}
    (hn : ComputableInPolyTime n e encUnary)
    (hf : ComputableInPolyTime (fun x : A × ℕ => f x.1 x.2) (encPair e encUnary) e') :
    ComputableInPolyTime (fun x => each (n x) (f x)) e (encList e') := by
  refine mapWithInput ?_ hf
  polytime

@[fun_prop] theorem many_time {n : A → ℕ} {f : A → ℕ → List B}
    (hn : ComputableInPolyTime n e encUnary)
    (hf : ComputableInPolyTime (fun x : A × ℕ => f x.1 x.2) (encPair e encUnary) (encList e')) :
    ComputableInPolyTime (fun x => many (n x) (f x)) e (encList e') := by
  refine flatMapWithInput ?_ hf
  polytime

end Poly.Face.Raw
