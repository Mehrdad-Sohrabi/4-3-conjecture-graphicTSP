import Gap.AdaptiveFour

/-!
# A colouring obstruction for the strict bound

If the adaptive saving is impossible, every minimal shore away from
the dummy consists of two vertices. Restoring such a pair keeps a
two-colouring. In particular an odd ring on unsuppressed vertices
suffices for the strict bound.
-/
noncomputable section
namespace Gap.Adaptive.Policy
open Finset GraphicTSP GraphicTSP.Matching Obstruction Peripheral Flexible
open scoped Classical
variable {J : MGraph} {b e : J.Edge} {i j : ℕ} {U : Finset ℕ}

def Coloured (J : MGraph) (f : ℕ → Bool) := ∀ e : J.Edge, f (J.ends e).1 ≠ f (J.ends e).2

lemma Coloured.adj {f : ℕ → Bool} (h : Coloured J f) (he : Joins e i j) : f i ≠ f j := by
  have := h e
  rcases he with he|he <;> rw [he] at this <;> first | exact this | exact this.symm

lemma pair_set (h : U.card = 2) (hi : i ∈ U) (hj : j ∈ U) (hne : i ≠ j) :
    U = {i,j} :=
  (eq_of_subset_of_card_le (insert_subset hi (singleton_subset_iff.mpr hj))
    (by rw [h,card_pair hne])).symm

lemma colour_pair (h : J.WF) (hs : J.verts.toFinset.card ≤ 2) (b : J.Edge) :
    ∃ f, Coloured J f := by
  let x := (J.ends b).1
  let y := (J.ends b).2
  have hm : ({x,y} : Finset ℕ) ⊆ J.verts.toFinset :=
    insert_subset (List.mem_toFinset.mpr (h.fst_mem b))
      (singleton_subset_iff.mpr (List.mem_toFinset.mpr (h.snd_mem b)))
  have hne : x ≠ y := h.fst_ne_snd b
  have eq := eq_of_subset_of_card_le hm (by rw [card_pair hne];exact hs)
  refine ⟨fun v => decide (v = x),fun e => ?_⟩
  have he := List.mem_toFinset.mpr (h.fst_mem e)
  have hf := List.mem_toFinset.mpr (h.snd_mem e)
  have hn := h.fst_ne_snd e
  rw [← eq,mem_insert,mem_singleton] at he hf
  simp only [ne_eq,decide_eq_decide]
  grind

namespace Side
variable (L : Side J)

lemma shrink (h : Valid b) (m : Minimal b L.U) (hn : ¬ Feasible b True) :
    L.U = {L.a,L.d} := by
  apply pair_set _ L.left L.right (L.distinct h)
  have hh : ¬ 3 ≤ L.U.card := fun hsize => hn (minimal h m hsize)
  have := L.two h
  omega

lemma obstruction (h : Valid b) (m : Minimal b L.U) (hn : ¬ Feasible b True) :
    ¬ Feasible ((L.rev h.wf).ship b) True := by
  intro hr
  have hi := cubic (L.inner h m) L.link (strict:=False) (fun h' => h'.elim)
  exact hn (L.merge h.wf h (L.recover h m) hi hr (fun _ => Or.inr trivial))

lemma restore_colour (h : Valid b) (hs : L.U = {L.a,L.d}) {f : ℕ → Bool}
    (hc : Coloured (L.rev h.wf).graph f) : ∃ g, Coloured J g := by
  have xy : f L.x ≠ f L.y := by
    have hh := hc (L.rev h.wf).link
    rw [(L.rev h.wf).ends_link] at hh
    exact hh
  let g (v : ℕ) := if v = L.a then f L.y else if v = L.d then f L.x else f v
  have ha : g L.a = f L.y := by simp [g]
  have hd : g L.d = f L.x := by simp [g,(L.distinct h).symm]
  have out (v) (hv : v ∉ L.U) : g v = f v := by
    rw [hs,mem_insert,mem_singleton] at hv
    simp [g,not_or.mp hv]
  refine ⟨g,fun e => ?_⟩
  rcases L.splits e h.wf with hm|hm|rfl|rfl
  · obtain ⟨hu,hv⟩ := (mem_filter.mp hm).2
    rw [hs,mem_insert,mem_singleton] at hu hv
    have := h.wf.fst_ne_snd e
    grind
  · obtain ⟨hu,hv⟩ := (mem_filter.mp hm).2
    rw [out _ ((L.complement _ (h.wf.fst_mem e)).mp hu),
      out _ ((L.complement _ (h.wf.snd_mem e)).mp hv)]
    have hh := hc ((L.rev h.wf).ship e)
    rw [(L.rev h.wf).ship_ends hm] at hh
    exact hh
  · have hx := out _ L.x_out
    rcases L.ax with he|he <;> rw [he] <;> dsimp <;> grind
  have hy := out _ L.y_out
  rcases L.dy with he|he <;> rw [he] <;> dsimp <;> grind

end Side

theorem colour (h : Valid b) (hn : ¬ Feasible b True) : ∃ f, Coloured J f := by
  generalize hsize : J.verts.toFinset.card = n
  induction n using Nat.strong_induction_on generalizing J with
  | ind n ih =>
    by_cases hc : Cubic3 J
    · have hs : ¬3 ≤ J.verts.toFinset.card := fun hs => hn (cubic hc b (fun _ => hs))
      exact colour_pair h.wf (by omega) b
    obtain ⟨U,m⟩ := choose h hc
    obtain ⟨L,rfl⟩ := side h.wf m.shore.1 m.shore.2.1
    have hr := (L.rev h.wf).valid h (L.recover h m)
    obtain ⟨f,hf⟩ := ih _ (lt_of_lt_of_eq (L.rev h.wf).smaller hsize)
      hr (L.obstruction h m hn) rfl
    exact L.restore_colour h (L.shrink h m hn) hf

end Gap.Adaptive.Policy
