import Poly.MarkTarget

/-! # The single-vertex case

There is no bipolar order in this case. The two-pole fallback still
tests precisely the downward exits because there are no internal loops.
-/
namespace Poly.Layout.Mandate
open Trim Gap Gap.Contraction Gap.Links GraphicTSP GraphicTSP.PolyTime Finset
open Turing.MultiTapeTM ComputableInPolyTime Gap.Missing Gap.Labelled Gap.Circle.Stem
open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E] {a b : E → Fin n}
    {G : MGraph} {v i j : Fin n} {e f : E} {U : Finset E} {s : List ℕ} {r : Rows}

open Poly.Outer.Direct
variable {S R H : Finset (Fin n)} {P : Fin n → Finset E} {A B : E → Fin n}
    {M : SimpleGraph (Fin n)} {rank : Fin n → ℕ}

variable {w : List ℕ} {q : Bool} {z : Pair}

variable {u : Fin n} {c : ℝ}

def PointTarget (a b : E → Fin n) (u : Fin n) (q : Bool) (c : ℝ) :=
  (q = true ∨ exits a u ≠ ∅) ∧
  ∀ T, Best a b u (exits a u) T → 2 * (units (exits a u) T : ℝ) ≤ c

theorem point_free (hr : exits a u = ∅) : PointTarget a b u true 0 :=
  ⟨.inl rfl,by simp [hr,units]⟩

theorem point_low (h : (exits a u).card = 1) : PointTarget a b u q 4 := by
  refine ⟨.inr (ne_empty_iff_nonempty.mpr (card_pos.mp (by omega))),?_⟩
  intro T _
  unfold units
  split <;> norm_num [h]

theorem point_pair (h : (exits a u).card = 2)
    (hs : Safe a b u (fun e => decide (e ∈ exits a u))) : PointTarget a b u q 4 := by
  refine ⟨.inr (ne_empty_iff_nonempty.mpr (card_pos.mp (by omega))),?_⟩
  intro T hb
  have hn := hb.finds ⟨_,h,Subset.rfl,hs⟩
  norm_num [units,h,hn]

namespace Tape
variable (D : Tape a b G)

theorem point_rule (h : Fits a b {u} rank s w) (hh : ∀ e, M.Adj (a e) (b e))
    (ht : PointTarget a b u q c) (hp : Emits D {u} s w q P) :
    Certified M a b {u} rank q c P := by
  let z := least (instanceFor G s w q)
  have hf : Flip a b a b {u} := fun _ => .inl ⟨rfl,rfl⟩
  have hd (e) (ha : a e ∈ ({u} : Finset (Fin n))) (hb : b e ∈ ({u} : Finset (Fin n))) :
      number G s z (b e).val < number G s z (a e).val :=
    (D.ne e ((mem_singleton.mp ha).trans (mem_singleton.mp hb).symm)).elim
  apply D.priced h hf hd hh (mem_singleton_self _) _ hp
  · rw [D.total_eq (q:=q) h hf hd hp,bill,sum_singleton]
    exact ht.2 _ (D.selected (D.exits_read h hf hd (mem_singleton_self _)) (hp u (mem_singleton_self _)))
  intro v hv hm
  obtain rfl := mem_singleton.mp hv
  exact ht.1.resolve_left (fun hq => hm (by simp [hq]))

end Tape
end Poly.Layout.Mandate
