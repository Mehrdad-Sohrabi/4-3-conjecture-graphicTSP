import Poly.Slim
import Poly.SuppressKernel

namespace Poly.Slim
open GraphicTSP Poly.Cut Finset
open Poly.Suppress hiding erase
variable {G H : MGraph} {x : G.Edge → ℝ} {A : Finset ℕ} {v : ℕ}

noncomputable def disc {G : MGraph} (x : G.Edge → ℝ) (A : Finset ℕ) :=
  ∑ e ∈ delta G A, (1 - x e)

theorem sub (x : G.Edge → ℝ) (A : Finset ℕ) :
    disc x A = ((delta G A).card : ℝ) - ∑ e ∈ delta G A, x e := by
  simp [disc,sum_sub_distrib]

structure Track (x : G.Edge → ℝ) (H : MGraph) : Prop where
  wf : H.WF
  live : ∀ e, x e < 1 → (G.ends e).1 ∈ H.verts ∧ (G.ends e).2 ∈ H.verts
  feas : ∀ A, Proper H A → 2 + disc x A ≤ (delta H A).card
  tight : ∀ e, x e < 1 → ∃ A, A ⊆ H.verts.toFinset ∧ e ∈ delta G A ∧
    ((delta H A).card : ℝ) ≤ 2 + disc x A

theorem initial (d : Data G x) (w : G.WF) : Track x G := by
  refine ⟨w,fun i _ => ⟨w.fst_mem i,w.snd_mem i⟩,?_,?_⟩
  · intro B hB
    rw [sub]
    linarith [d.cut B hB]
  intro e _
  obtain ⟨A,ha,hc⟩ := d.tight e
  refine ⟨G.verts.toFinset ∩ A,inter_subset_left,?_,?_⟩
  · rwa [restrict_delta w]
  rw [sub,restrict_delta w,hc]
  linarith

theorem disc_eq (d : Data G x) {B : Finset ℕ}
    (h : ∀ e, x e < 1 → (e ∈ delta G A ↔ e ∈ delta G B)) :
    disc x A = disc x B := by
  unfold disc delta
  rw [sum_filter,sum_filter]
  apply sum_congr rfl
  intro e _
  by_cases he : x e < 1
  · simp only [← boundary,h e he]
  have ht := le_antisymm (d.cap e) (le_of_not_gt he)
  simp [ht]

theorem disc_flip (d : Data G x) (q : Track x H) (A : Finset ℕ) :
    disc x (H.verts.toFinset \ A) = disc x A := by
  apply disc_eq d
  intro e he
  obtain ⟨h,k⟩ := q.live e he
  simp [h,k] <;> tauto

theorem zero_of_two (d : Data G x) (q : Track x H)
    (h : Proper H A) (hc : (delta H A).card ≤ 2) (e : G.Edge) (he : x e < 1) :
    e ∉ delta G A := by
  intro h1
  have hp : 0 < disc x A :=
    sum_pos' (fun i _ => sub_nonneg.mpr (d.cap i)) ⟨e,h1,sub_pos.mpr he⟩
  have hb : ((delta H A).card : ℝ) ≤ 2 := by exact_mod_cast hc
  linarith [q.feas A h]

theorem retain (dw : G.WF) (d : Data G x) (q : Track x H)
    (s : Smooth H [] v) (e : G.Edge) (he : x e < 1) :
    (G.ends e).1 ∈ (Suppress.erase H v).verts ∧
    (G.ends e).2 ∈ (Suppress.erase H v).verts := by
  obtain ⟨a,b,ha,_⟩ := pair_shape s.pair false
  have hi : a ∈ Uset H [v] false := pins_ok q.wf (by simp [ha])
  simp at hi
  have hh := zero_of_two d q (A:={v}) ⟨singleton_subset_iff.mpr
    (List.mem_toFinset.mpr s.mem),singleton_nonempty _,a,hi.1,by simpa using hi.2⟩
    (by rw [delta_singleton q.wf,s.removed q.wf]) e he
  simp at hh
  have := dw.fst_ne_snd e
  have := q.live e he
  simp only [s.mem_erase]
  grind

end Poly.Slim
