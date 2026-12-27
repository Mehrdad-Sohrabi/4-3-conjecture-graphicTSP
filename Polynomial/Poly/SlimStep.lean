import Poly.SlimCut
namespace Poly.Slim
open GraphicTSP Poly.Cut Finset
open Poly.Suppress hiding erase
variable {G H : MGraph} {x : G.Edge → ℝ} {A : Finset ℕ} {v : ℕ}


theorem shrink (s : Smooth H [] v) (h : A ⊆ H.verts.toFinset) (hv : v ∉ A) :
    (delta (Suppress.erase H v) A).card ≤ (delta H A).card := by
  have hs : A ⊆ Uset H [v] false := by
    intro i hi
    have hx : i ≠ v := by intro he; exact hv (he ▸ hi)
    simp [List.mem_toFinset.mp (h hi),hx]
  obtain ⟨a,b,ha,hb⟩ := pair_shape s.pair false
  rw [Suppress.erase,child_delta,account hs,hb,ha]
  by_cases h₁ : a ∈ A <;> by_cases h₂ : b ∈ A <;>
    simp [Cut.cost,count,fee,h₁,h₂] <;> omega

theorem advance (dw : G.WF) (d : Data G x) (q : Track x H)
    (s : Smooth H [] v) : Track x (Suppress.erase H v) := by
  refine ⟨s.good q.wf,retain dw d q s,?_,?_⟩
  · rintro A ⟨hsub,hne,i,hi,hi'⟩
    have ha : v ∉ A := fun h => (s.mem_erase.mp (List.mem_toFinset.mp (hsub h))).2 rfl
    have hs : A ⊆ H.verts.toFinset :=
      fun _ h => List.mem_toFinset.mpr (s.mem_erase.mp (List.mem_toFinset.mp (hsub h))).1
    obtain ⟨hu,hv⟩ := s.mem_erase.mp hi
    rcases s.lift_cut q.wf ha with h|h <;> rw [h]
    · exact q.feas _ ⟨hs,hne,i,hu,hi'⟩
    have he : disc x A = disc x (insert v A) := by
      apply disc_eq d
      intro e he
      obtain ⟨h₁,h₂⟩ := retain dw d q s e he
      simp [(s.mem_erase.mp h₁).2,(s.mem_erase.mp h₂).2]
    rw [he]
    exact q.feas _ ⟨insert_subset (List.mem_toFinset.mpr s.mem) hs,insert_nonempty _ _,
      i,hu,by simp [hv,hi']⟩
  intro e he
  obtain ⟨A,hs,ha,hc⟩ := q.tight e he
  have alt : ∃ B, B ⊆ H.verts.toFinset ∧ v ∉ B ∧ e ∈ delta G B ∧
      ((delta H B).card : ℝ) ≤ 2 + disc x B := by
    by_cases hv : v ∈ A
    · refine ⟨_,sdiff_subset (t:=A),by simp [hv],?_,?_⟩
      · obtain ⟨h₁,h₂⟩ := q.live e he
        simp [h₁,h₂] at ha ⊢
        tauto
      rwa [disc_flip d q,complement q.wf]
    exact ⟨A,hs,hv,ha,hc⟩
  obtain ⟨B,hb,hv,h₁,h₂⟩ := alt
  refine ⟨B,?_,h₁,le_trans (Nat.cast_le.mpr (shrink s hb hv)) h₂⟩
  intro i hi
  exact List.mem_toFinset.mpr (s.mem_erase.mpr
    ⟨List.mem_toFinset.mp (hb hi),fun heq => hv (heq ▸ hi)⟩)

theorem track_core (dw : G.WF) (d : Data G x) : Track x (core G []) :=
  preserve (P:=Track x) (initial d dw) [] (fun _ _ => advance dw d)

end Poly.Slim
