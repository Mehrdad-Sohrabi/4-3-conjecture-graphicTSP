import Poly.UnlockSupply

/-! # The cut and length identities for two simultaneous insertions -/
namespace Poly.Unlock.Patches
open GraphicTSP Poly.Trim Poly.Block Poly.Unlock.Seam
open Finset Gap Gap.Blocks Gap.Replacement
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {S T : Finset V}
    {n : ℕ} {f : Fin n ≃ V} {A : Rows} {u v : ↥S} {a b : ↥T}

abbrev Mat (V : Type) := V → V → ℕ

def joined (M : Mat V) (N : Mat ↥S) (O : Mat ↥T) : Mat V :=
  fun x y => M x y + Blocks.extend N x y + Blocks.extend O x y

def Split (S U : Finset V) := (shore S U).Nonempty ∧ shore S U ≠ univ

structure Exterior (G : SimpleGraph V) (S T : Finset V) (M : Mat V) : Prop where
  symm : ∀ i j, M i j = M j i
  supp : ∀ i j, ¬ G.Adj i j → M i j = 0
  conn : ∀ U : Finset V, U.Nonempty → U ≠ univ → ¬ Split S U → ¬ Split T U → 0 < cut M U

variable {M : Mat V} {N : Mat ↥S} {O : Mat ↥T}

theorem degree (x : V) :
    deg (joined M N O) x = deg M x + deg (Blocks.extend N) x + deg (Blocks.extend O) x := by
  simp [deg, joined, sum_add_distrib]

theorem size (M : Mat V) (N : Mat ↥S) (O : Mat ↥T) :
    Gap.length (joined M N O) = Gap.length M + Gap.length N + Gap.length O := by
  simp only [Gap.length,degree,sum_add_distrib,total_extend,Nat.cast_add,add_div]

lemma ext_symm (hn : Physical (part G S) N) (x y : V) :
    Blocks.extend N x y = Blocks.extend N y x := by
  unfold Blocks.extend
  split_ifs
  · exact hn.symm _ _
  all_goals rfl

lemma ext_supp (hn : Physical (part G S) N) (x y : V) (h : ¬ G.Adj x y) :
    Blocks.extend N x y = 0 := by
  unfold Blocks.extend
  split_ifs
  · exact hn.supp _ _ h
  all_goals rfl

theorem physical (hm : Exterior G S T M) (hn : Physical (part G S) N)
    (ho : Physical (part G T) O) : Physical G (joined M N O) := by
  constructor
  · intro x y
    unfold joined
    rw [hm.symm x y,ext_symm hn x y,ext_symm ho x y]
  · intro x y h
    unfold joined
    rw [hm.supp _ _ h,ext_supp hn _ _ h,ext_supp ho _ _ h]
  intro U hU hU'
  have eq : cut (joined M N O) U = cut M U + cut N (shore S U) + cut O (shore T U) := by
    rw [← cut_extend,← cut_extend]
    simp [joined,cut,sum_add_distrib]
  rw [eq]
  by_cases hs : Split S U
  · have := hn.conn _ hs.1 hs.2
    omega
  by_cases ht : Split T U
  · have := ho.conn _ ht.1 ht.2
    omega
  have := hm.conn U hU hU' hs ht
  omega

end Poly.Unlock.Patches
