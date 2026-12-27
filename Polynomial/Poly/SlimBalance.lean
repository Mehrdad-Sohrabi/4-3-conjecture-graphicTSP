import Poly.SlimStep
import Poly.CutTree
namespace Poly.Slim
open GraphicTSP Poly.Cut Finset
open Poly.Suppress hiding erase
variable {G H : MGraph} {x : G.Edge → ℝ} {A : Finset ℕ} {v : ℕ}


theorem balance (dw : G.WF) (d : Data G x) (q : Track x H) :
    ∑ a ∈ H.verts.toFinset, disc x {a} =
      2 * ((G.edges.length : ℝ) - ∑ e, x e) := by
  unfold disc delta
  simp only [sum_filter]
  rw [sum_comm]
  trans ∑ e, 2 * (1 - x e)
  · apply sum_congr rfl
    intro e _
    by_cases ht : x e < 1
    · obtain ⟨ha,hb⟩ := q.live e ht
      have hs : (H.verts.toFinset.filter fun v => ¬ ((G.ends e).1 ∈ ({v} : Finset ℕ) ↔
          (G.ends e).2 ∈ ({v} : Finset ℕ))) = {(G.ends e).1,(G.ends e).2} := by
        ext v
        have := dw.fst_ne_snd e
        simp only [mem_filter,List.mem_toFinset,mem_singleton,mem_insert]
        grind
      rw [← sum_filter,hs,sum_pair (dw.fst_ne_snd e)]
      ring
    have he := le_antisymm (d.cap e) (le_of_not_gt ht)
    simp [he]
  rw [← mul_sum,sum_sub_distrib]
  simp [MGraph.Edge]

theorem singleton (k : Kernel H) (hv : v ∈ H.verts) : Proper H {v} := by
  have h := card_erase_add_one (List.mem_toFinset.mpr hv)
  rw [List.toFinset_card_of_nodup k.wf.nodup] at h
  have hc : 2 ≤ H.verts.length := k.order
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (H.verts.toFinset.erase v).card by omega)
  exact ⟨singleton_subset_iff.mpr (List.mem_toFinset.mpr hv),singleton_nonempty _,
    a,List.mem_toFinset.mp (mem_erase.mp ha).2,by simpa using (mem_erase.mp ha).1⟩

theorem all_live (dw : G.WF) (d : Data G x) (q : Track x H) (k : Kernel H)
    (hd : G.edges.length + H.card = H.edges.length + G.card)
    (low : ∑ e, x e < (G.card : ℝ) + 1/2) (hv : v ∈ H.verts) :
    0 < disc x {v} := by
  by_contra! hn
  have hh (a : ℕ) (ha : a ∈ H.verts) : disc x {a} ≤ 1 := by
    have he := q.feas _ (singleton k ha)
    rw [delta_singleton k.wf,k.cubic a ha] at he
    norm_num at he
    linarith
  have ht : ∑ a ∈ H.verts.toFinset.erase v, disc x {a} ≤
      ∑ _a ∈ H.verts.toFinset.erase v, (1 : ℝ) :=
    sum_le_sum fun a ha => hh a (List.mem_toFinset.mp (mem_erase.mp ha).2)
  rw [sum_const,nsmul_eq_mul,mul_one] at ht
  have he := balance dw d q
  rw [← add_sum_erase _ _ (List.mem_toFinset.mpr hv)] at he
  have hr : ((H.verts.toFinset.erase v).card : ℝ) + 1 = H.card := by
    exact_mod_cast (card_erase_add_one (List.mem_toFinset.mpr hv)).trans
      (List.toFinset_card_of_nodup k.wf.nodup)
  have ha : (G.edges.length : ℝ) + H.card = H.edges.length + (G.card : ℝ) :=
    by exact_mod_cast hd
  have hb : (H.card : ℝ) * 3 = 2 * H.edges.length := by exact_mod_cast k.edges
  linarith

end Poly.Slim
