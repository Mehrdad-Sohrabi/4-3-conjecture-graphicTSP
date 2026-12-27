import Poly.ArcHostRoom

/-! # Carrying arbitrary earlier edge tables to the full graph

Reconstruction uses actual endpoint labels, so suppressed rows, reordered
edges and even entirely empty masks are covered by one argument. -/
namespace Poly.ArcHost
open Poly.Weave Poly.Trim Poly.Block Poly.Unlock Poly.Unlock.Register GraphicTSP
open GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Gap Finset
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} {H K : MGraph}

def compress (K : MGraph) (T : Rows) := fill K.verts.length fun i j =>
  matrixEntry T (K.verts.getD i 0) (K.verts.getD j 0)

def carry (n : ℕ) (H K : MGraph) (x : List ℕ) :=
  encodeRow K (compress K (put n H x))

theorem compress_time : ComputableInPolyTime
    (fun p : MGraph × Rows => compress p.1 p.2)
    (encPair encMGraph ER) ER := by
  unfold compress
  apply fill_time
  · fun_prop
  unfold matrixEntry ER EL
  fun_prop

theorem carry_time : ComputableInPolyTime
    (fun p : (ℕ × MGraph × MGraph) × List ℕ => carry p.1.1 p.1.2.1 p.1.2.2 p.2)
    (encPair (encPair encUnary (encPair encMGraph encMGraph)) EL) EL := by
  have h := fst (encPair encUnary (encPair encMGraph encMGraph)) EL
  have ht := put_time.comp (h.fst'.prod (h.snd'.fst'.prod (snd _ _)))
  exact encode_time.comp (h.snd'.snd'.prod (compress_time.comp (h.snd'.snd'.prod ht)))

theorem compress_read (z : Inside G S K) (T : Rows) (i j : ↥S) :
    back (numbering z) (compress K T) i j = tourMatrix n T i.val j.val := by
  rw [back,compress,read_fill]
  let f := locate_station z
  have he (v : ↥S) : K.verts.getD (numbering z |>.symm v).val 0 = v.val.val := by
    have hm := f.get (f.chart.symm v)
    rw [f.chart.apply_symm_apply] at hm
    exact hm
  dsimp only
  rw [he,he]
  rfl

lemma put_symm (z : Inside G S H) (x : List ℕ) (i j : Fin n) :
    tourMatrix n (put n H x) i j = tourMatrix n (put n H x) j i := by
  rw [z.written]
  exact Labelled.matrix_symm _ _ _ _ _

lemma put_zero (z : Inside G S H) (x : List ℕ) (i j : Fin n) (hi : i ∉ S) :
    tourMatrix n (put n H x) i j = 0 :=
  Nat.eq_zero_of_le_zero ((single_le_sum (f:=tourMatrix n (put n H x) i)
    (fun _ _ => Nat.zero_le _) (mem_univ j)).trans_eq (z.outside i hi))

theorem carry_read (z : Inside G S H) (u : Inside G S K) (hu : Full u G) (x : List ℕ) :
    tourMatrix n (put n K (carry n H K x)) = tourMatrix n (put n H x) := by
  funext i j
  by_cases hi : i ∈ S
  · by_cases hj : j ∈ S
    · let B := compress K (put n H x)
      have hs (i j : ↥S) : back (numbering u) B i j = back (numbering u) B j i := by
        rw [compress_read,compress_read]
        exact put_symm z _ _ _
      have hh (i j : ↥S) (hn : ¬(Blocks.part G S).Adj i j) : back (numbering u) B i j = 0 := by
        rw [compress_read]
        exact z.constrained _ _ hn
      exact (restored u hu hs hh ⟨i,hi⟩ ⟨j,hj⟩).trans (compress_read u _ _ _)
    rw [put_symm u,put_symm z,put_zero u _ _ _ hj,put_zero z _ _ _ hj]
  rw [put_zero u _ _ _ hi,put_zero z _ _ _ hi]

end Poly.ArcHost
