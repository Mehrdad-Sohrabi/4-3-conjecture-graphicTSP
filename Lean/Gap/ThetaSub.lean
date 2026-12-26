import Gap.ThetaExact
import Gap.Orient

/-!
# Tightness within the subcubic class

In the theta family, the two endpoints have three neighbors and
every internal vertex has two. The same family therefore certifies
the sharp lower bound even when the host must be subcubic.
-/

namespace Gap
open Finset
open scoped Classical

def IsSubcubicBound (r : ℝ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (x : V → V → ℝ),
    4 ≤ Fintype.card V → Feasible G x → Subcubic G →
    ∃ t, Tour G t ∧ length t ≤ r * cost x

namespace Theta

theorem subcubic (n : ℕ) : Subcubic (graph n) := by
  intro u
  have h : ∃ p : Fin 3 → V n, ∀ v, Adj u v → v ∈ univ.image p := by
    rcases u with (_|_) | ⟨c,j⟩
    · refine ⟨fun b => pt b 1, ?_⟩
      rintro v ⟨⟨b,i⟩, ⟨ha,hz⟩|⟨hz,ha⟩⟩
      · have hi : i.val = 0 := (pt_src b i.val).mp ha.symm
        exact mem_image.mpr ⟨b, mem_univ _, by simpa only [z,hi] using hz.symm⟩
      · have hi : i.val + 1 = 0 := (pt_src b (i.val+1)).mp hz.symm
        omega
    · refine ⟨fun b => pt b (n+1), ?_⟩
      rintro v ⟨⟨b,i⟩, ⟨ha,hz⟩|⟨hz,ha⟩⟩
      · have hi : n+1 < i.val := (pt_dst b i.val).mp ha.symm
        omega
      · have hi : n+1 < i.val+1 := (pt_dst b (i.val+1)).mp hz.symm
        have hei : i.val = n+1 := by omega
        exact mem_image.mpr ⟨b, mem_univ _, by simpa only [a,hei] using ha.symm⟩
    · refine ⟨fun b => if b = 0 then pt c j.val else pt c (j.val+2), ?_⟩
      rintro v ⟨⟨b,i⟩, ⟨ha,hz⟩|⟨hz,ha⟩⟩
      · obtain ⟨hb,hi⟩ := (pt_internal b c i.val j).mp ha.symm
        exact mem_image.mpr ⟨1, mem_univ _, by simpa [z,hb,hi] using hz.symm⟩
      · obtain ⟨hb,hi⟩ := (pt_internal b c (i.val+1) j).mp hz.symm
        have hei : i.val = j.val := by omega
        exact mem_image.mpr ⟨0, mem_univ _, by simpa [a,hb,hei] using ha.symm⟩
  obtain ⟨p,hp⟩ := h
  apply le_trans (card_le_card (t := univ.image p) (fun v hv => hp v (mem_filter.mp hv).2))
  exact card_image_le.trans (by simp)

theorem subcubic_lower_bound {r : ℝ} (hr : IsSubcubicBound r) : 4 / 3 ≤ r := by
  by_contra! h
  have hd : 0 < 4 - 3*r := by linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (2 / (4 - 3*r))
  have hlarge := (div_lt_iff₀ hd).mp hn
  have hc : 4 ≤ Fintype.card (V n) := by
    simp [V]
    omega
  obtain ⟨t,ht,hcost⟩ := hr (graph n) (unit n) hc (unit_feasible n) (subcubic n)
  rw [cost_unit] at hcost
  nlinarith [length_ge ht]

end Theta

end Gap
