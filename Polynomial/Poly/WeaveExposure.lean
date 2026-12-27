import Poly.WeaveOpen

namespace Poly.Weave
open Poly.Block Poly.Block.Matrix Poly.Repair Poly.Trim Poly.Layout GraphicTSP GraphicTSP.Input
open GraphicTSP.Search GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Gap Finset
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {t A : Rows} {s : List ℕ} {p : Common}
  {S : Finset (Fin n)} {base : Fin n} {h : Fin n → ℕ}
open Poly.Coupling.Physical Gap.Labelled
variable {H : MGraph} {x : List ℕ} {σ : Type} {T : σ → ℕ → ℕ} {w : Witness σ}

def active (d : Border) (s : List ℕ) := d.filter fun e => s.contains e.1 && !s.contains e.2

theorem exposure (d : Border) (i : ℕ) (s : List ℕ)
    (hl : ∀ e ∈ d, e.1 ∈ s → e.2 ∉ s) :
    exitsAt (active d s) i + due d s i =
    if i ∈ s then exitsAt d i else 2 * due d s i := by
  induction d with
  | nil => simp [due,active,exitsAt]
  | cons e d ih =>
    have hh := hl e List.mem_cons_self
    have hi := ih (fun z hz => hl z (List.mem_cons_of_mem _ hz))
    have ha : active (e::d) s = if e.1 ∈ s ∧ e.2 ∉ s then e :: active d s else active d s := by
      simp [active,List.filter_cons]
    have hd : due (e::d) s i =
        if e.2 = i ∧ ¬ (e.1 ∈ s ↔ e.2 ∈ s) then due d s i + 1 else due d s i := by
      have he : (s.contains e.1 != s.contains e.2) = true ↔ ¬ (e.1 ∈ s ↔ e.2 ∈ s) := by
        rw [bne_iff_ne,ne_eq,Bool.eq_iff_iff,List.contains_iff_mem,List.contains_iff_mem]
      unfold due
      rw [List.filter_cons]
      simp only [Bool.and_eq_true,beq_iff_eq,he]
      split <;> rfl
    have hx (l : Border) : exitsAt (e::l) i =
        (if e.1 = i ∨ e.2 = i then 1 else 0) + exitsAt l i := rfl
    rw [ha,hd,hx]
    by_cases hi' : i ∈ s <;> simp only [hi',ite_true,ite_false] at hi ⊢
    all_goals
      split_ifs <;> first | omega | (rw [hx];split <;> grind) | grind

end Poly.Weave
