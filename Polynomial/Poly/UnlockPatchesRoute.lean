import Poly.UnlockPatchesGlue
import Poly.UnlockPatchesDraw

/-! # Routing a supplied exterior matrix through both computed pieces -/
namespace Poly.Unlock.Patches
open GraphicTSP Poly.Trim Poly.Block Poly.Unlock.Seam
open Finset Gap Gap.Blocks Gap.Replacement
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {S T : Finset V}
    {n : ℕ} {f : Fin n ≃ V} {A : Rows} {u v : ↥S} {a b : ↥T}

variable {L K : List ℕ} {B D : Trim.Pair}

def charge (u v : ↥S) (p : Bool) (x : V) : ℕ :=
  if p = true ∧ (x = u.val ∨ x = v.val) then 1 else 0

lemma even_charge (t : Ticket f G A S u v L B) (p : Bool) (x : V) :
    Even (deg (Blocks.extend (t.state p)) x + charge u v p x) := by
  rw [deg_extend,Nat.even_iff]
  by_cases hx : x ∈ S
  · rw [dite_eq_left hx]
    have hy := t.odd p ⟨x,hx⟩
    rw [Nat.odd_iff] at hy
    simp only [Subtype.ext_iff] at hy
    unfold charge
    split_ifs with h
    · have := hy.mpr h
      omega
    have := mt hy.mp h
    omega
  have hu : x ≠ u.val := fun he => hx (he ▸ u.property)
  have hv : x ≠ v.val := fun he => hx (he ▸ v.property)
  simp [hx,charge,hu,hv]

variable (s : Ticket f G A S u v L B) (t : Ticket f G A T a b K D)

def row (A M : Rows) (L K : List ℕ) (B D : Trim.Pair) (p q : Bool) :=
  paint A.length M (L,select B p) (K,select D q)

include s t

lemma listed (M : Rows) (p q : Bool) :
    row A M L K B D p q ∈ menu (A,M) := by
  exact List.mem_map.mpr ⟨_,List.mem_flatMap.mpr ⟨_,s.listed p,
    List.mem_map.mpr ⟨_,t.listed q,rfl⟩⟩,rfl⟩

lemma read (hA : Codes A (G.comap f)) (M : Rows) (p q : Bool) :
    back f (row A M L K B D p q) = joined (back f M) (s.state p) (t.state q) := by
  have hc (x : V) : coords f x = (f.symm x).val := rfl
  funext x y
  simp only [row,paint,hA.1,back,read_fill,← hc,joined]
  rw [Bud.slip_read s.numbering,Bud.slip_read t.numbering]
  rfl

theorem route (hA : Codes A (G.comap f)) (M : Rows) (p q : Bool)
    (hm : Exterior G S T (back f M)) :
    let m := back f (row A M L K B D p q)
    Physical G m ∧ ∀ x, Odd (deg m x) ↔
      Odd (deg (back f M) x + charge u v p x + charge a b q x) := by
  dsimp only
  rw [read s t hA]
  refine ⟨physical hm (s.physical p) (t.physical q),fun x => ?_⟩
  have hs := even_charge s p x
  have ht := even_charge t q x
  rw [Nat.even_iff] at hs ht
  rw [degree,Nat.odd_iff,Nat.odd_iff]
  omega

end Poly.Unlock.Patches
