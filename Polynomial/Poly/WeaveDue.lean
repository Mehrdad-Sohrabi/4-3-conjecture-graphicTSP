import Poly.WeaveCheck

/-! # Reading the selected exterior occurrences

The dictionary can point into any list of flags, for example the final
row after station projections. A label has its physical ordered endpoints
and one index in that row. Parallel incidences keep their multiplicities.
-/
namespace Poly.Weave
open Poly.Block Poly.Block.Matrix Poly.Repair Poly.Trim Poly.Layout GraphicTSP GraphicTSP.Input
open GraphicTSP.Search GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Gap Finset
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {t A : Rows} {s : List ℕ} {p : Common}
  {S : Finset (Fin n)} {base : Fin n} {h : Fin n → ℕ}
open Gap.Ear Gap.Contraction Gap.Labelled
variable {M : SimpleGraph (Fin n)} {X : Wiring M G} {k : Member M}
  {D : ↥X.labels → Bool} {B : X.Wire → Bool}

abbrev Dictionary := List (ℕ × (ℕ × ℕ))
abbrev EDictionary := encList (encPair encUnary (encPair encUnary encUnary))

def pickBorder (l : Dictionary) (x : List Bool) :=
  (l.filter fun e => x.getD e.1 false).map Prod.snd

theorem pickBorder_time : ComputableInPolyTime
    (fun z : Dictionary × List Bool => pickBorder z.1 z.2)
    (encPair EDictionary Program.EB) EBorder := by
  unfold pickBorder EDictionary EBorder Program.EB
  polytime

def Tracks (X : Wiring M G) (D : ↥X.labels → Bool) (d : Border) : Prop :=
  (∀ e ∈ d, e.1 < n) ∧ ∀ f : (ℕ × ℕ) → Bool,
    (d.filter f).length =
      ∑ e, if D e && f ((X.start e).val,(X.stop e).val) then 1 else 0

def Addressed (X : Wiring M G) (l : Dictionary) (key : ↥X.labels → ℕ) :=
  ∃ idx : ↥X.labels ≃ Fin l.length,
    ∀ e, l.get (idx e) = (key e, (X.start e).val,(X.stop e).val)

theorem Addressed.tracks {l : Dictionary} {key : ↥X.labels → ℕ} (h : Addressed X l key)
    (x : List Bool) :
    Tracks X (fun e => x.getD (key e) false) (pickBorder l x) := by
  obtain ⟨idx,hidx⟩ := h
  constructor
  · intro e he
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp he
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (List.mem_filter.mp hd).1
    obtain ⟨a,rfl⟩ := idx.surjective i
    rw [hidx]
    exact Fin.isLt _
  intro f
  have count (ys : Dictionary) :
      ((pickBorder ys x).filter f).length =
        (ys.map (fun z => if x.getD z.1 false && f z.2 then 1 else 0)).sum := by
    induction ys with
    | nil => rfl
    | cons a ys ih =>
      unfold pickBorder at *
      cases ha : x.getD a.1 false <;> cases hb : f a.2 <;> simp only [List.filter_cons,ha,hb,Bool.false_eq_true,ite_false,ite_true,List.map_cons,List.length_cons,List.sum_cons,ih,Bool.false_and,Bool.true_and,zero_add,add_comm]
  rw [count]
  let F := fun z : ℕ × (ℕ × ℕ) => if x.getD z.1 false && f z.2 then 1 else 0
  have eq : l.map F = List.ofFn fun i => F (l.get i) := by
    apply List.ext_getElem <;> simp
  change (l.map F).sum = _
  rw [eq,List.sum_ofFn,← idx.sum_comp]
  simp only [F,hidx]

end Poly.Weave
