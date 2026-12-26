import Gap.AdaptiveNumbering

/-! # The three orders that define the adaptive kernel orientation -/
noncomputable section
namespace Gap.Adaptive.Peripheral
open Finset GraphicTSP
open scoped Classical
variable {J : MGraph} {S T : Finset ℕ} {z c x y : ℕ} {b : J.Edge}

structure Zones (J : MGraph) (b : J.Edge) (z c : ℕ) (S T : Finset ℕ) : Prop where
  kernel : Primitive J
  simple : SimpleStars J
  connected : ThreeConnected J
  port : Joins b z c
  start : RimAt J z S
  finish : RimAt J c T ∨ T = {c}
  separate : Disjoint S T

def collapse (z c : ℕ) (S T : Finset ℕ) (v : ℕ) :=
  if v ∈ S then z else if v ∈ T then c else v

abbrev Meet (S : Finset ℕ) (z : ℕ) := ↥(S.erase z)
abbrev Fork (T : Finset ℕ) (c : ℕ) := {v // v ∈ T ∧ (v ≠ c ∨ T = {c})}

structure Plan (J : MGraph) (z c : ℕ) (S T : Finset ℕ) where
  h : ℕ → ℕ
  src : Meet S z → ℕ → ℕ
  dst : Fork T c → ℕ → ℕ
  outer : Numbered J J.verts.toFinset (collapse z c S T) z c h
  inner₁ : ∀ x, Numbered J S id z x.val (src x)
  inner₂ : ∀ y, Numbered J T id y.val c (dst y)

lemma RimAt.number (H : RimAt J z S) (h : Primitive J) (hx : x ∈ S) (hy : y ∈ S)
    (hne : x ≠ y) : ∃ r, Numbered J S id x y r := by
  refine Peripheral.number ?_ hx hy hne
  intro i hi
  have eq : S.filter (fun v => id v ≠ i) = S.erase i := by ext v; simp; tauto
  rw [eq]
  exact H.connected.delete h.wf H.induced (by simpa using hi)

namespace Zones
variable (A : Zones J b z c S T)
include A

lemma src_mem : z ∈ S := A.start.contains
lemma dst_mem : c ∈ T := A.finish.elim (fun h => h.contains) (fun h => h.symm ▸ mem_singleton_self _)
lemma ne : z ≠ c := (Obstruction.vertices A.kernel.wf A.port).2.2
lemma s_out : z ∉ T := disjoint_left.mp A.separate A.src_mem
lemma t_out : c ∉ S := disjoint_left.mp A.separate.symm A.dst_mem
lemma src_vert {v} (hv : v ∈ S) : v ∈ J.verts := A.start.induced.verts A.kernel.wf _ hv
lemma dst_vert {v} (hv : v ∈ T) : v ∈ J.verts := by
  rcases A.finish with h|h
  · exact h.induced.verts A.kernel.wf _ hv
  rw [h,mem_singleton] at hv
  exact hv.symm ▸ (Obstruction.vertices A.kernel.wf A.port).2.1

lemma first (v) : collapse z c S T v = z ↔ v ∈ S := by
  have h₁ := A.ne
  have h₂ := A.src_mem
  unfold collapse
  split_ifs <;> grind

lemma last (v) : collapse z c S T v = c ↔ v ∈ T := by
  have h₁ := A.ne
  have h₂ := A.dst_mem
  have h₃ : v ∈ S → v ∉ T := fun hv => disjoint_left.mp A.separate hv
  unfold collapse
  split_ifs <;> grind

lemma outside {v} (hv : v ∉ S) (hw : v ∉ T) (i) :
    collapse z c S T i = collapse z c S T v ↔ i = v := by
  have h₁ := A.src_mem
  have h₂ := A.dst_mem
  unfold collapse
  split_ifs <;> grind

lemma plan : Nonempty (Plan J z c S T) := by
  let π := collapse z c S T
  have hs : π z = z := (A.first _).mpr A.src_mem
  have ht : π c = c := (A.last _).mpr A.dst_mem
  have conn (i) (him : i ∈ J.verts.toFinset.image π) :
      Together J (J.verts.toFinset.filter fun v => π v ≠ i) := by
    by_cases he : i = z
    · subst i
      rw [show J.verts.toFinset.filter (fun v => π v ≠ z) = J.verts.toFinset \ S by
        ext v; simp [π,A.first]]
      exact A.start.complement
    by_cases hf : i = c
    · subst i
      rw [show J.verts.toFinset.filter (fun v => π v ≠ c) = J.verts.toFinset \ T by
        ext v; simp [π,A.last]]
      rcases A.finish with h|h
      · exact h.complement
      rw [h,sdiff_singleton_eq_erase]
      exact A.connected.delete A.kernel.wf c
    by_cases hi : i ∈ S ∨ i ∈ T
    · have hh (v) : π v ≠ i := by
        unfold π collapse
        split_ifs <;> grind
      obtain ⟨v,_,hv⟩ := mem_image.mp him
      exact (hh _ hv).elim
    rw [show J.verts.toFinset.filter (fun v => π v ≠ i) = J.verts.toFinset.erase i by
      ext v; simp only [mem_filter,mem_erase]
      unfold π collapse; split_ifs <;> grind]
    exact A.connected.delete A.kernel.wf i
  obtain ⟨h,H⟩ := number conn (List.mem_toFinset.mpr (A.src_vert A.src_mem))
    (List.mem_toFinset.mpr (A.dst_vert A.dst_mem)) (by rw [hs,ht]; exact A.ne)
  have one (x : Meet S z) : ∃ r, Numbered J S id z x.val r :=
    A.start.number A.kernel A.src_mem (mem_erase.mp x.property).2
      (Ne.symm (mem_erase.mp x.property).1)
  have two (y : Fork T c) : ∃ r, Numbered J T id y.val c r := by
    rcases y.property.2 with hn|hy
    · rcases A.finish with h|h
      · exact h.number A.kernel y.property.1 A.dst_mem hn
      have := y.property.1
      exact (hn (mem_singleton.mp (h ▸ this))).elim
    have he : y.val = c := mem_singleton.mp (hy ▸ y.property.1)
    rw [he,hy]
    refine ⟨fun _ => 0,?_,?_,?_,?_⟩ <;> simp
  choose src hsrc using one
  choose dst hdst using two
  exact ⟨⟨h,src,dst,H,hsrc,hdst⟩⟩

end Zones
end Gap.Adaptive.Peripheral
