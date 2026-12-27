import Poly.Finish
import Poly.Affine
import Poly.CoupleMean

/-! # Deterministic selection from a priced law
The machine gets the candidates. The masses are proof data.
-/
namespace Poly
open GraphicTSP Turing.MultiTapeTM ComputableInPolyTime Coupling
variable {n : ℕ} {G : SimpleGraph (Fin n)}

def Available (G : SimpleGraph (Fin n)) (ys : Menu) (l : List ℕ) : Prop :=
  l ∈ ys ∧ (ofSimpleGraph G).IsTour ((ofSimpleGraph G).mult l)

def HasLaw (G : SimpleGraph (Fin n)) (ys : Menu) : Prop :=
  ∃ p : Law (List ℕ), Valid p ∧
    (∀ z ∈ p.cells, Available G ys z.value) ∧
    3 * (p.mean (fun l => (l.sum : ℚ)) : ℝ) ≤ 4 * (Gap.LP G - 1)

theorem of_matrix {t : Fin n → Fin n → ℕ} (ht : Gap.Tour G t) (ys : Menu)
    (hm : encodeMatrix G t ∈ ys) (hc : 3 * Gap.length t ≤ 4 * (Gap.LP G - 1)) :
    HasLaw G ys := by
  let p : Law (List ℕ) := ⟨1,[⟨encodeMatrix G t,1⟩]⟩
  have hv : Valid p := by
    refine ⟨Nat.zero_lt_one, ?_, rfl⟩
    intro z hz
    rw [show z = ⟨encodeMatrix G t,1⟩ from List.mem_singleton.mp hz]
    exact Nat.zero_lt_one
  refine ⟨p,hv,?_,?_⟩
  · intro z hz
    rw [show z = ⟨encodeMatrix G t,1⟩ from List.mem_singleton.mp hz]
    exact ⟨hm,(translates G ht).1⟩
  · have hmean : p.mean (fun l => (l.sum : ℚ)) = ((encodeMatrix G t).sum : ℚ) := by
      simp [p,Law.mean,weighted]
    rw [hmean, Rat.cast_natCast, (translates G ht).2]
    exact hc

theorem law_bound (hn : 4 ≤ n) (hg : G.Connected) {ys : Menu} (h : HasLaw G ys) :
    3 * ((finish (graphInput G,ys)).length : ℝ) ≤ 4 * (Gap.LP G - 1) := by
  obtain ⟨p,hp,hs,hc⟩ := h
  have ha : ((finish (graphInput G,ys)).length : ℚ) ≤ p.mean (fun l => (l.sum : ℚ)) := by
    rw [← hp.mean_const ((finish (graphInput G,ys)).length : ℚ)]
    apply Law.mean_mono
    intro z hz
    obtain ⟨hm,ht⟩ := hs z hz
    exact_mod_cast (finish_spec (by omega) hg ys).2.2 _ hm ht
  have hb : ((finish (graphInput G,ys)).length : ℝ) ≤
      (p.mean (fun l => (l.sum : ℚ)) : ℝ) := by exact_mod_cast ha
  linarith

theorem by_bound {f : GraphInput → Menu} (hf : ComputableInPolyTime f encGraphInput encMenu)
    (h : ∀ {m : ℕ} (H : SimpleGraph (Fin m)), 4 ≤ m → H.Connected →
      2 * Gap.LP H + 1 < 3 * (m:ℝ) →
      3 * ((finish (graphInput H,f (graphInput H))).length : ℝ) ≤ 4 * (Gap.LP H - 1)) :
    Solves (fromMenu f) := by
  refine ⟨fromMenu_time hf,?_⟩
  intro m H hn hg
  refine ⟨(finish_spec (by omega) hg _).1,?_⟩
  rcases le_or_gt (3 * (m:ℝ)) (2 * Gap.LP H + 1) with hh|hh
  · exact high_lp hn hg hh _
  rw [Int.le_floor]
  unfold fromMenu
  push_cast
  linarith [h H hn hg hh]

theorem by_law {f : GraphInput → Menu} (hf : ComputableInPolyTime f encGraphInput encMenu)
    (h : ∀ {m : ℕ} (H : SimpleGraph (Fin m)), 4 ≤ m → H.Connected →
      2 * Gap.LP H + 1 < 3 * (m:ℝ) → HasLaw H (f (graphInput H))) :
    Solves (fromMenu f) :=
  by_bound hf (fun H hn hg hl => law_bound hn hg (h H hn hg hl))

end Poly
