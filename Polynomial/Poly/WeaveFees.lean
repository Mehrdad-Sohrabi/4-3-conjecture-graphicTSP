import Poly.WeaveAutomatic
import Poly.WeaveMeans

/-! # Paying for selected exits and for at most one reserve -/
namespace Poly.Weave
open Poly.Block Poly.Block.Matrix Poly.Repair Poly.Trim Poly.Layout GraphicTSP GraphicTSP.Input
open GraphicTSP.Search GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Gap Finset
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {t A : Rows} {s : List ℕ} {p : Common}
  {S : Finset (Fin n)} {base : Fin n} {h : Fin n → ℕ}
open Poly.Coupling.Physical Gap.Labelled
variable {H : MGraph} {x : List ℕ} {σ : Type} {T : σ → ℕ → ℕ} {w : Witness σ}
variable {I : Type} [Fintype I] {weight : I → ℝ} {u : Station} {r : I → Common}
open Gap.Ear Gap.Contraction
variable {M : SimpleGraph (Fin n)} {X : Wiring M G} {k : Member M}
  {D : I → ↥X.labels → Bool}

noncomputable def leaving (X : Wiring M G) (k : Member M) :=
  univ.filter fun e : ↥X.labels => X.start e ∈ fiber k

omit [Fintype I] in
theorem out_count (hx : ∀ i, Tracks X (D i) (r i).2.2)
    (hs : elems n u.1.1.verts = fiber k) (i : I) :
    (outgoing (r i) u.1.1.verts).length =
    ∑ e ∈ leaving X k, if D i e then 1 else 0 := by
  rw [outgoing,(hx i).2,leaving,sum_filter]
  have hv (a : Fin n) : a.val ∈ u.1.1.verts ↔ a ∈ fiber k := by rw [← hs,mem_elems]
  refine sum_congr rfl fun e _ => ?_
  have hn (he : X.start e ∈ fiber k) : X.stop e ∉ fiber k := by
    intro hb
    exact X.unequal e ((mem_fiber.mp he).trans (mem_fiber.mp hb).symm)
  simp only [Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,List.contains_iff_mem,hv]
  split_ifs <;> grind

theorem out_mean (hx : ∀ i, Tracks X (D i) (r i).2.2)
    (hs : elems n u.1.1.verts = fiber k)
    (hm : ∀ e, (∑ i, if D i e then weight i else 0) = 2/3) :
    ∑ i, weight i * (3 * ((outgoing (r i) u.1.1.verts).length : ℝ)) =
    2*((leaving X k).card : ℝ) := by
  simp only [out_count hx hs,Nat.cast_sum,mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ _e ∈ leaving X k, (2 : ℝ) := by
      apply sum_congr rfl
      intro e _
      rw [show (2:ℝ) = 3 * (∑ i, if D i e then weight i else 0) from by rw [hm];norm_num,mul_sum]
      exact sum_congr rfl fun i _ => by cases D i e <;> simp [mul_comm]
    _ = _ := by simp [mul_comm]

theorem reserve_mean (hx : ∀ i, Tracks X (D i) (r i).2.2)
    (hs : elems n u.1.1.verts = fiber k)
    (hp : ∀ i, 0 ≤ weight i) (hw : ∑ i, weight i = 1)
    (hm : ∀ e, (∑ i, if D i e then weight i else 0) = 2/3)
    (ha : (leaving X k).Nonempty) :
    ∑ i, weight i * (3 * ((pay (r i) u).length : ℝ)) ≤ 2*((leaving X k).card : ℝ) + 2 := by
  obtain ⟨a,ha⟩ := ha
  have ht (i) : (pay (r i) u).length ≤
      (outgoing (r i) u.1.1.verts).length + (if D i a then 0 else 2) := by
    unfold pay
    dsimp only
    split
    · rename_i hc
      have he := List.isEmpty_iff.mp ((Bool.and_eq_true _ _).mp hc).1
      have hh : D i a ≠ true := by
        intro hd
        have hpos : 0 < (outgoing (r i) u.1.1.verts).length := by
          rw [out_count hx hs]
          exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨_,ha,by simp [hd]⟩
        simp [he] at hpos
      simp [hh]
    exact Nat.le_add_right _ _
  rw [← out_mean hx hs hm]
  have eq : (2:ℝ) = ∑ i, (6 * weight i - 6 * (if D i a then weight i else 0)) := by
    rw [sum_sub_distrib,← mul_sum,← mul_sum,hw,hm]
    norm_num
  rw [eq,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have hh : ((pay (r i) u).length : ℝ) ≤
      (outgoing (r i) u.1.1.verts).length + (if D i a then (0:ℝ) else 2) := by
    exact_mod_cast ht i
  have hb := mul_le_mul_of_nonneg_left hh (hp i)
  cases he : D i a <;> simp [he] at hb ⊢ <;> linarith

end Poly.Weave
