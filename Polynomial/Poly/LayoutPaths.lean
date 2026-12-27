import Poly.LayoutGrowthTree

/-! # Deciding ancestor relations and pruning a represented rooted tree -/
namespace Poly.Layout
open Trim Gap Gap.Links GraphicTSP GraphicTSP.PolyTime
open Turing.MultiTapeTM ComputableInPolyTime Finset

abbrev Wood := ℕ × Rows × List ℕ
abbrev EW := encPair encUnary (encPair ER EL)

def below (w : Wood) (i j : ℕ) :=
  (component w.2.1 w.2.2 j).contains i

def childOf (w : Wood) (i : ℕ) := (row w.2.1 i).headD 0

def kept (w : Wood) (m : List ℕ) (i : ℕ) :=
  i == w.1 || w.2.2.any fun j => m.contains j && below w i j

def pruning (w : Wood) (m : List ℕ) : Wood :=
  (w.1,w.2.1,w.2.2.filter (kept w m))

def Growth.sweep (p : Growth.Data) : Wood :=
  (p.1.2.2,(List.range p.1.1.length).map fun i => [Growth.parent p i],p.2)

variable {α : Type} {e : α ↪ List Bool} {w : α → Wood}
    {i j : α → ℕ} {m : α → List ℕ}

@[fun_prop] theorem below_time (hw : ComputableInPolyTime w e EW)
    (hi : ComputableInPolyTime i e encUnary) (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun t => below (w t) (i t) (j t)) e encBool := by
  unfold below
  fun_prop

@[fun_prop] theorem childOf_time (hw : ComputableInPolyTime w e EW)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun t => childOf (w t) (i t)) e encUnary := by
  unfold childOf
  fun_prop

@[fun_prop] theorem kept_time (hw : ComputableInPolyTime w e EW)
    (hm : ComputableInPolyTime m e EL) (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun t => kept (w t) (m t) (i t)) e encBool := by
  unfold kept
  fun_prop

@[fun_prop] theorem pruning_time (hw : ComputableInPolyTime w e EW)
    (hm : ComputableInPolyTime m e EL) :
    ComputableInPolyTime (fun t => pruning (w t) (m t)) e EW := by
  unfold pruning EW EL
  fun_prop

theorem Growth.sweep_time : ComputableInPolyTime Growth.sweep Growth.ED EW := by
  unfold Growth.sweep EW ER EL
  fun_prop

structure TreeRead {V : Type} (I : V → ℕ) (w : Wood) (T : Links.Tree V) : Prop where
  inj : Function.Injective I
  names : ∀ i, i ∈ w.2.2 ↔ ∃ v, I v = i
  bound : ∀ v, I v < w.2.1.length
  root : w.1 = I T.root
  par : ∀ x, row w.2.1 (I x) = [I (T.parent x)]

variable {V : Type} {T : Links.Tree V} {w : Wood} {I : V → ℕ} {m : List ℕ}
    {x y : V} {D : V → Prop}

namespace TreeRead
variable (h : TreeRead I w T)
include h

theorem named (x) : I x ∈ w.2.2 := (h.names _).mpr ⟨x,rfl⟩

theorem parent (x) : childOf w (I x) = I (T.parent x) := by simp [childOf,h.par]

theorem under (x y) : below w (I x) (I y) ↔ T.Below x y := by
  rw [below,List.contains_iff_mem]
  constructor
  · intro hh
    have ha := sound (p:=((w.2.1,I y),w.2.2)) (fun i => ∃ z, I z = i ∧ T.Below z y)
      (fun _ _ he => ⟨y,he.symm,T.refl _⟩)
      (by
        rintro i _ _ ⟨z,rfl,hz⟩ he
        change i ∈ row w.2.1 (I z) at he
        rw [h.par,List.mem_singleton] at he
        exact ⟨_,he.symm,(T.parent_step _).trans hz⟩) _ hh
    obtain ⟨z,hz,hr⟩ := ha
    exact h.inj hz ▸ hr
  rintro ⟨k,rfl⟩
  induction k with
  | zero => exact comp_self (h.named y)
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact closed (h.named _) (.inr ⟨_,ih,by simp [h.par]⟩)

theorem keeps (hm : ∀ i, I i ∈ m ↔ D i) (x : V) :
    kept w m (I x) ↔ T.Kept D x := by
  simp only [kept,Bool.or_eq_true,beq_iff_eq,h.root,h.inj.eq_iff,
    List.any_eq_true,Bool.and_eq_true,List.contains_iff_mem]
  refine or_congr Iff.rfl ?_
  constructor
  · rintro ⟨j,hj,hj',hh⟩
    obtain ⟨y,rfl⟩ := (h.names j).mp hj
    exact ⟨y,(hm _).mp hj',(h.under _ _).mp hh⟩
  rintro ⟨y,hy,hh⟩
  exact ⟨_,h.named y,(hm _).mpr hy,(h.under _ _).mpr hh⟩

theorem prunes (hm : ∀ i, I i ∈ m ↔ D i) :
    TreeRead (fun x => I x.val) (pruning w m) (T.pruned D) := by
  refine ⟨h.inj.comp Subtype.val_injective,?_,fun v => h.bound v.val,h.root,fun x => h.par x.val⟩
  intro i
  rw [pruning]
  dsimp only
  rw [List.mem_filter]
  constructor
  · rintro ⟨hi,hk⟩
    obtain ⟨v,rfl⟩ := (h.names i).mp hi
    exact ⟨⟨v,(h.keeps hm _).mp hk⟩,rfl⟩
  rintro ⟨v,rfl⟩
  exact ⟨h.named v.val,(h.keeps hm _).mpr v.property⟩

end TreeRead

theorem Growth.Fits.spans [Fintype V] [DecidableEq V] {H F : SimpleGraph V} {r : V}
    {p : Growth.Data} (h : Growth.Fits I H F r p) (hb : ∀ i, I i < p.1.1.length) :
    ∃ T : Links.Tree V, TreeRead I (Growth.sweep p) T ∧ T.root = r ∧
    (∀ i, i ≠ r → H.Adj i (T.parent i)) ∧
    (∀ i j, F.Adj i j → T.parent i = j ∨ T.parent j = i) := by
  obtain ⟨T,hr,hp,_,ha,hf⟩ := h.tree
  refine ⟨T,⟨h.host.inj,h.host.names,?_,by rw [hr,h.root];rfl,?_⟩,hr,ha,hf⟩
  · intro i
    simpa [Growth.sweep] using hb i
  intro x
  rw [hp]
  exact row_range (fun i => [Growth.parent p i]) (⟨_,hb x⟩ : Fin p.1.1.length)

end Poly.Layout
