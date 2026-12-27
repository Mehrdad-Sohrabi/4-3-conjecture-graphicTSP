import Poly.SuppressLift
/-! # Bridgeless subcubic graphs remain bridgeless and subcubic -/
namespace Poly.Suppress
open GraphicTSP Cut Finset

structure Body (G : MGraph) : Prop where
  wf : G.WF
  strong : Strong G 2
  high : ∀ v ∈ G.verts, G.deg v ≤ 3
  order : 2 ≤ G.card

variable {G : MGraph} {T : Ids} {v i : ℕ}

theorem order_of_two (hw : G.WF) {x y : ℕ} (hx : x ∈ G.verts) (hy : y ∈ G.verts)
    (hne : x ≠ y) : 2 ≤ G.card := by
  have hh : ({x,y} : Finset ℕ) ⊆ G.verts.toFinset :=
    insert_subset (List.mem_toFinset.mpr hx) (singleton_subset_iff.mpr (List.mem_toFinset.mpr hy))
  have ht := card_le_card hh
  rw [card_pair hne,List.toFinset_card_of_nodup hw.nodup] at ht
  exact ht

namespace Body

variable (h : Body G)
include h

theorem low (hv : v ∈ G.verts) : 2 ≤ G.deg v := by
  have hu : (G.verts.toFinset.erase v).Nonempty := by
    have hh := card_erase_add_one (List.mem_toFinset.mpr hv)
    rw [List.toFinset_card_of_nodup h.wf.nodup] at hh
    have hc : 2 ≤ G.verts.length := h.order
    exact card_pos.mp (by omega)
  obtain ⟨a,ha⟩ := hu
  rw [← delta_singleton h.wf]
  exact h.strong _ ⟨singleton_subset_iff.mpr (List.mem_toFinset.mpr hv),
    singleton_nonempty _,a,List.mem_toFinset.mp (mem_erase.mp ha).2,by
      simpa using (mem_erase.mp ha).1⟩

theorem not_double (hv : v ∈ G.verts) (hn : 3 ≤ G.card)
    (hp : pins G [v] false = [i,i]) : False := by
  have hx : i ∈ Uset G [v] false := pins_ok h.wf (by simp [hp])
  have he : Uset G [v] false = G.verts.toFinset.erase v := by
    ext w; simp [and_comm]
  have hn' : 2 ≤ (Uset G [v] false).card := by
    have hh := card_erase_add_one (List.mem_toFinset.mpr hv)
    rw [List.toFinset_card_of_nodup h.wf.nodup] at hh
    rw [he]; unfold MGraph.card at hn; omega
  have hsub : ({i} : Finset ℕ) ⊆ Uset G [v] false := singleton_subset_iff.mpr hx
  have ha := account hsub
  rw [delta_singleton h.wf,hp] at ha
  have hsu : Uset G [v] false \ {i} ⊆ Uset G [v] false := sdiff_subset
  have ht := h.strong _ ⟨subset_U hsu,by
    apply card_pos.mp;rw [card_sdiff_of_subset hsub,card_singleton];omega,
    v,hv,by simp⟩
  rw [account hsu,kept_flip h.wf,hp] at ht
  simp [count] at ht ha
  have := h.high i (in_U.mp hx).1
  omega

theorem smooth (hv : v ∈ G.verts) (hd : G.deg v = 2) (ht : v ∉ T)
    (hn : 3 ≤ G.card) : Smooth G T v := by
  have hp := (pair_deg h.wf v).mpr hd
  obtain ⟨a,b,he,_⟩ := pair_shape hp false
  refine ⟨hv,ht,hp,?_⟩
  rw [he]
  change a ≠ b
  intro hab
  subst b
  exact h.not_double hv hn he

theorem step (s : Smooth G T v) : Body (erase G v) := by
  refine ⟨s.good h.wf,s.strong h.wf h.strong,?_,?_⟩
  · intro a ha
    rw [s.retain_degree h.wf ha]
    exact h.high _ (s.mem_erase.mp ha).1
  obtain ⟨a,b,ha,_⟩ := pair_shape s.pair false
  have ht (j : ℕ) (hj : j ∈ pins G [v] false) : j ∈ (erase G v).verts :=
    child_mem.mpr (.inl (pins_ok h.wf hj))
  exact order_of_two (s.good h.wf) (ht a (by simp [ha])) (ht b (by simp [ha])) (s.pins_ne ha)

theorem many_of_mixed (hv : v ∈ G.verts) (hd : G.deg v = 2)
    (hi : i ∈ G.verts) (hi' : G.deg i = 3) : 3 ≤ G.card := by
  by_contra! hn
  have hne : i ≠ v := by intro he; subst i; omega
  have he : ({i,v} : Finset ℕ) = G.verts.toFinset := by
    apply eq_of_subset_of_card_le (insert_subset (List.mem_toFinset.mpr hi)
      (singleton_subset_iff.mpr (List.mem_toFinset.mpr hv)))
    rw [card_pair hne,List.toFinset_card_of_nodup h.wf.nodup]
    exact Nat.le_of_lt_succ hn
  have hc := complement h.wf {v}
  rw [← he,show ({i,v} : Finset ℕ) \ {v} = {i} by simp [hne]] at hc
  have hh := congrArg Finset.card hc
  rw [delta_singleton h.wf,delta_singleton h.wf] at hh
  omega

end Body
end Poly.Suppress
