import Poly.SuppressCount

/-! # Parity and component accounting for one step -/
namespace Poly.Suppress
open GraphicTSP Coupling Coupling.Stack Coupling.Stack.Bits Coupling.Source
open Cut

def singles (G : MGraph) (x : List Bool) := G.size (G.ind (G.bits x))
def degree (G : MGraph) (x : List Bool) (a : ℕ) := G.degOf (G.ind (G.bits x)) a
noncomputable def rankSum (G : MGraph) (x : List Bool) :=
  singles G x + components G x

theorem degree_external {G : MGraph} (h : G.WF) (x : List Bool) {a : ℕ}
    (ha : a ∉ G.verts) : degree G x a = 0 := by
  rw [degree,degree_marks h]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hl : (G.ends i).1 ≠ a := fun he => ha (he ▸ h.fst_mem i)
  have hr : (G.ends i).2 ≠ a := fun he => ha (he ▸ h.snd_mem i)
  simp [unitFee,hl,hr]

namespace Smooth
variable {G : MGraph} {T : Ids} {v : ℕ} (s : Smooth G T v)
include s

theorem parity (hw : G.WF) (x : List Bool) (a : ℕ) :
    degree G (restore G v x) a % 2 = degree (erase G v) x a % 2 := by
  obtain ⟨i,j,hc⟩ := List.length_eq_two.mp (show (cuts G [v]).length = 2 from
    beq_iff_eq.mp s.pair)
  rw [degree,degree,degree_marks hw,degree_marks (s.good hw),
    s.weigh hw hc x _ (unit_sym a),s.weigh_erase hc]
  simp only [unitFee]
  split_ifs <;> omega

theorem rank (hw : G.WF) (x : List Bool) :
    rankSum G (restore G v x) = rankSum (erase G v) x + 1 := by
  obtain ⟨i,j,hc⟩ := List.length_eq_two.mp (show (cuts G [v]).length = 2 from
    beq_iff_eq.mp s.pair)
  have hs (H : MGraph) (y : List Bool) : singles H y = marks H y (fun _ _ => 1) := rfl
  rw [rankSum,rankSum,s.count hw,hs,hs,s.weigh hw hc _ _ (fun _ _ => rfl),s.weigh_erase hc]
  split <;> omega

end Smooth
end Poly.Suppress
