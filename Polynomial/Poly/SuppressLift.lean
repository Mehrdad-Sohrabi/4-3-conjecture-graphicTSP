import Poly.Suppress
/-! # Lifting cuts across a degree-two shortcut -/
namespace Poly.Suppress
open GraphicTSP Cut Finset

variable {G : MGraph} {T : Ids} {A : Finset ℕ} {v i : ℕ}

theorem restrict_delta (hw : G.WF) (A : Finset ℕ) :
    delta G (G.verts.toFinset ∩ A) = delta G A := by
  ext e
  simp [hw.fst_mem,hw.snd_mem]

theorem pair_deg (hw : G.WF) (v : ℕ) : pair G [v] = true ↔ G.deg v = 2 := by
  rw [pair,beq_iff_eq,cuts_size]
  simp [delta_singleton hw]

namespace Smooth
variable (s : Smooth G T v)
include s

theorem removed (hw : G.WF) : G.deg v = 2 := (pair_deg hw v).mp s.pair

theorem vertices : (erase G v).verts.toFinset = Uset G [v] false := by
  ext a
  simp [s.mem_erase]

theorem direct {x y : ℕ} (hp : pins G [v] false = [x,y])
    (hs : A ⊆ (erase G v).verts.toFinset) (ho : ¬(x ∈ A ∧ y ∈ A)) :
    (delta (erase G v) A).card = (delta G A).card := by
  rw [s.vertices] at hs
  obtain ⟨a,b,ha,hb⟩ := pair_shape s.pair false
  rw [hp] at ha
  simp at ha
  obtain ⟨rfl,rfl⟩ := ha
  rw [erase,child_delta,account hs,hb,hp]
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;>
    simp [Cut.cost,count,fee,hx,hy] at *

theorem retain_degree (hw : G.WF) (hi : i ∈ (erase G v).verts) :
    (erase G v).deg i = G.deg i := by
  obtain ⟨a,b,hp,_⟩ := pair_shape s.pair false
  have hs := singleton_subset_iff.mpr (List.mem_toFinset.mpr hi)
  rw [← delta_singleton (s.good hw),← delta_singleton hw,s.direct hp hs]
  exact fun h => s.pins_ne hp ((mem_singleton.mp h.1).trans (mem_singleton.mp h.2).symm)

theorem lift_cut (hw : G.WF) (ha : v ∉ A) :
    (delta (erase G v) A).card = (delta G A).card ∨
    (delta (erase G v) A).card = (delta G (insert v A)).card := by
  obtain ⟨a,b,hp,_⟩ := pair_shape s.pair false
  by_cases ho : a ∈ A ∧ b ∈ A
  · right
    have he : G.verts.toFinset \ insert v A = (erase G v).verts.toFinset \ A := by
      ext x
      simp only [mem_sdiff,List.mem_toFinset,s.mem_erase,mem_insert]
      tauto
    rw [← complement (s.good hw) A,← complement hw (insert v A),he]
    exact s.direct hp sdiff_subset (fun h => (mem_sdiff.mp h.1).2 ho.1)
  left
  have he : G.verts.toFinset ∩ A = (erase G v).verts.toFinset ∩ A := by
    ext x
    simp only [mem_inter,List.mem_toFinset,s.mem_erase]
    grind
  rw [← restrict_delta (s.good hw) A,← restrict_delta hw A,he]
  exact s.direct hp inter_subset_left
    (fun h => ho ⟨(mem_inter.mp h.1).2,(mem_inter.mp h.2).2⟩)

theorem strong (hw : G.WF) {k : ℕ} (hk : Strong G k) : Strong (erase G v) k := by
  rintro A ⟨hsub,hne,i,hi,hi'⟩
  have ha : v ∉ A := fun h => (s.mem_erase.mp (List.mem_toFinset.mp (hsub h))).2 rfl
  have hs : A ⊆ G.verts.toFinset :=
    fun _ h => List.mem_toFinset.mpr (s.mem_erase.mp (List.mem_toFinset.mp (hsub h))).1
  obtain ⟨hu,hv⟩ := s.mem_erase.mp hi
  rcases s.lift_cut hw ha with h|h <;> rw [h]
  · exact hk _ ⟨hs,hne,i,hu,hi'⟩
  exact hk _ ⟨insert_subset (List.mem_toFinset.mpr s.mem) hs,insert_nonempty _ _,
    i,hu,by simp [hv,hi']⟩

end Smooth
end Poly.Suppress
