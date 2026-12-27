import Poly.CutLift
/-! # Preservation of cubicity and edge connectivity -/
namespace Poly.Cut
open GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Poly.Splits
open Finset
variable {G : MGraph} {A T : Finset ℕ} {S : Ids} {k : ℕ}
variable {b : Bool} {x y : ℕ}

theorem child_mem :
    x ∈ (child G S b).verts ↔ x ∈ Uset G S b ∨ (¬pair G S ∧ x = hub G S b) := by
  unfold child
  dsimp only
  by_cases hp : pair G S <;> simp [Uset,hp]

theorem child_wf (h : Kernel G) (hs : Split G S) (b : Bool) : (child G S b).WF := by
  have hd : (side G S b).Nodup := h.wf.nodup.filter _
  have hu (v : ℕ) (hv : v ∈ Uset G S b) : v ∈ (child G S b).verts :=
    child_mem.mpr (.inl hv)
  constructor
  · by_cases hp : pair G S
    · simpa [child,hp] using hd
    change ((side G S b) ++ if pair G S then [] else [hub G S b]).Nodup
    rw [ite_eq_right hp,List.nodup_append]
    refine ⟨hd,by simp,?_⟩
    intro v hv w hw he
    obtain rfl := List.mem_singleton.mp hw
    exact hub_out hs b (he ▸ List.mem_toFinset.mpr hv)
  intro p hp
  rcases List.mem_append.mp hp with hp|hp
  · by_cases he : pair G S
    · obtain ⟨x,y,hh,hv⟩ := pair_shape he b
      rw [hv] at hp
      obtain rfl := List.mem_singleton.mp hp
      exact ⟨hu _ (pins_ok h.wf (by simp [hh])),hu _ (pins_ok h.wf (by simp [hh])),
        pin_distinct h hs hh⟩
    simp only [virtuals,he,Bool.false_eq_true,ite_false] at hp
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    have hi' : pin G S b i ∈ Uset G S b := pins_ok h.wf (List.mem_map.mpr ⟨i,hi,rfl⟩)
    exact ⟨hu _ hi',child_mem.mpr (.inr ⟨he,rfl⟩),ne_of_mem_of_not_mem hi' (hub_out hs b)⟩
  obtain ⟨hl,hr,hn⟩ := kept_ok h.wf (show p ∈ kept G S b from hp)
  exact ⟨hu _ hl,hu _ hr,hn⟩

theorem child_cubic (h : Kernel G) (hs : Split G S) (b : Bool) : (child G S b).IsCubic := by
  intro v hv
  rw [← delta_singleton (child_wf h hs b)]
  rcases child_mem.mp hv with hi|⟨hp,rfl⟩
  · have he := shift hs (singleton_subset_iff.mpr hi) (by
      intro x y hh hx hy
      exact pin_distinct h hs hh ((mem_singleton.mp hx).trans (mem_singleton.mp hy).symm))
    rw [he,delta_singleton h.wf,h.cubic _ (in_U.mp hi).1]
  have he : ((child G S b).verts.toFinset \ {hub G S b}) = Uset G S b := by
    ext i
    rw [mem_sdiff,List.mem_toFinset,child_mem,mem_singleton]
    have hn := hub_out hs b
    grind
  rw [← complement (child_wf h hs b) {hub G S b},he]
  have hc : (cuts G S).length = 3 := by
    simp only [Split,good,decide_eq_true_eq] at hs
    simp [pair] at hp
    omega
  have h₁ : (pins G S b).length = 3 := by simp [pins,hc]
  rw [child_delta,virtual_cost hp (hub_out hs b)]
  have hz : cost (Uset G S b) (kept G S b) = 0 := by
    unfold cost
    have he : (kept G S b).map (fee (Uset G S b)) = (kept G S b).map (fun _ => (0:ℕ)) := by
      apply List.map_congr_left
      intro p hp'
      obtain ⟨hl,hr,_⟩ := kept_ok h.wf hp'
      simp [fee,hl,hr]
    rw [he]
    simp
  have hu : count (Uset G S b) (pins G S b) = (pins G S b).length := by
    unfold count
    have he : (pins G S b).map (fun v => if v ∈ Uset G S b then 1 else 0 : ℕ → ℕ) =
        (pins G S b).map (fun _ => (1:ℕ)) := by
      apply List.map_congr_left
      intro v hv
      exact ite_eq_left (pins_ok h.wf hv)
    rw [he]
    simp
  rw [hz,hu,h₁,zero_add]

theorem retained_lower (h : Kernel G) (hs : Split G S) (hk : Strong G k)
    (ha : Proper (child G S b) A) (hle : A ⊆ Uset G S b) :
    k ≤ (delta (child G S b) A).card := by
  by_cases hp : ∀ x y, pins G S b = [x,y] → x ∈ A → y ∈ A → False
  · rw [shift hs hle hp]
    exact hk _ (parent_proper hs hle ha.2.1)
  push Not at hp
  obtain ⟨x,y,hxy,hx,hy⟩ := hp
  have hh : pair G S := by
    have hh := congrArg List.length hxy
    simpa [pins,pair] using hh
  obtain ⟨u,v,hu,hv⟩ := pair_shape hh b
  rw [hxy] at hu
  simp at hu
  obtain ⟨rfl,rfl⟩ := hu
  let T := Uset G S b \ A
  have ht : T ⊆ Uset G S b := sdiff_subset
  have hn : T.Nonempty := by
    obtain ⟨i,hi,hi'⟩ := ha.2.2
    exact ⟨i,mem_sdiff.mpr ⟨(child_mem.mp hi).resolve_right (by simp [hh]),hi'⟩⟩
  have hbound := hk _ (parent_proper hs ht hn)
  rw [account ht,kept_flip h.wf,hxy] at hbound
  rw [child_delta,hv]
  simpa [T,cost,count,fee,hx,hy] using hbound

end Poly.Cut

namespace Poly.Cut
open GraphicTSP GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Poly.Splits
open Finset
variable {G : MGraph} {A T : Finset ℕ} {S : Ids} {k : ℕ}
variable {b : Bool}

theorem child_strong (h : Kernel G) (hs : Split G S) (hk : Strong G k) (b : Bool) :
    Strong (child G S b) k := by
  intro A ha
  by_cases hn : hub G S b ∈ A
  · rw [← complement (child_wf h hs b) A]
    apply retained_lower h hs hk (opposite ha)
    intro i hi
    obtain ⟨hi,hi'⟩ := mem_sdiff.mp hi
    exact (child_mem.mp (List.mem_toFinset.mp hi)).resolve_right
      (fun he => hi' (he.2.symm ▸ hn))
  apply retained_lower h hs hk ha
  intro i hi
  exact (child_mem.mp (List.mem_toFinset.mp (ha.1 hi))).resolve_right
    (fun he => hn (he.2 ▸ hi))

theorem child_kernel (h : Kernel G) (hs : Split G S) (b : Bool) :
    Kernel (child G S b) := by
  refine ⟨child_wf h hs b,child_cubic h hs b,child_strong h hs h.strong b,?_⟩
  have := hs.shape
  cases b <;> omega

end Poly.Cut
