import Gap.AdaptivePairCuts

/-! # Completing a minimal shore and retaining the original dummy on the other side -/
noncomputable section
namespace Gap.Adaptive.Policy
open Finset GraphicTSP GraphicTSP.Matching Obstruction Peripheral Flexible
open scoped Classical
variable {J : MGraph} {b : J.Edge} {U S : Finset ℕ}

def Candidate (b : J.Edge) (U : Finset ℕ) :=
  Proper J U ∧ (boundary J U).card = 2 ∧ (J.ends b).1 ∉ U ∧ (J.ends b).2 ∉ U

structure Minimal (b : J.Edge) (U : Finset ℕ) : Prop where
  shore : Candidate b U
  minimal : ∀ S, Candidate b S → S ⊆ U → S = U

lemma choose (h : Valid b) (hn : ¬Cubic3 J) : ∃ U, Minimal b U := by
  have exists_cut : ∃ S, Proper J S ∧ (boundary J S).card = 2 := by
    by_contra! hh
    refine hn ⟨h.wf,h.cubic,?_⟩
    intro S hs hp hne
    have hu : Proper J S := ⟨hs,hp,hne⟩
    have := hh S hu
    have := h.two hu
    omega
  let F := J.verts.toFinset.powerset.filter (Candidate b)
  have ne : F.Nonempty := by
    obtain ⟨S,hs,hc⟩ := exists_cut
    have eq := h.away hs hc
    rw [Cubic3.cross_mem] at eq
    by_cases hh : (J.ends b).1 ∈ S
    · obtain ⟨i,hi,hi'⟩ := hs.2.2
      have he : (J.ends b).2 ∈ S := by tauto
      exact ⟨J.verts.toFinset \ S,mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset,
        ⟨sdiff_subset,⟨i,mem_sdiff.mpr ⟨List.mem_toFinset.mpr hi,hi'⟩⟩,
          _,h.wf.fst_mem b,fun h' => (mem_sdiff.mp h').2 hh⟩,
        by rw [boundary_complement h.wf,hc],
        fun h' => (mem_sdiff.mp h').2 hh,fun h' => (mem_sdiff.mp h').2 he⟩⟩
    exact ⟨S,mem_filter.mpr ⟨mem_powerset.mpr hs.1,hs,hc,hh,by tauto⟩⟩
  obtain ⟨U,hu,hm⟩ := exists_min_image F card ne
  exact ⟨U,⟨(mem_filter.mp hu).2,fun S hs hsub => eq_of_subset_of_card_le hsub
    (hm S (mem_filter.mpr ⟨mem_powerset.mpr hs.1.1,hs⟩))⟩⟩

namespace Side
variable (L : Side J)

lemma inner_lower (h : Valid b) (m : Minimal b L.U) (hs : Proper L.graph S)
    (ha : L.a ∉ S) : 3 ≤ (boundary L.graph S).card := by
  have hsu : S ⊆ L.U := L.verts ▸ hs.1
  obtain ⟨i,hi,hn⟩ := hs.2.2
  have hp : Proper J S := ⟨hsu.trans L.sub,hs.2.1,i,List.mem_toFinset.mp
    (L.sub ((L.mem _).mp hi)),hn⟩
  rw [← L.lift h.wf hsu ha]
  by_contra! he
  have := h.two hp
  have eq := m.minimal S ⟨hp,by omega,fun h' => m.shore.2.2.1 (hsu h'),
    fun h' => m.shore.2.2.2 (hsu h')⟩ hsu
  exact ha (eq.symm ▸ L.left)

lemma inner (h : Valid b) (m : Minimal b L.U) : Cubic3 L.graph := by
  refine ⟨L.wf h,(L.regular h).cubic,?_⟩
  rintro S hs hn ⟨i,hi,hi'⟩
  by_cases ha : L.a ∈ S
  · rw [← boundary_complement (L.wf h)]
    exact L.inner_lower h m ⟨sdiff_subset,⟨i,mem_sdiff.mpr ⟨List.mem_toFinset.mpr hi,hi'⟩⟩,
      L.a,(L.mem _).mpr L.left,fun he => (mem_sdiff.mp he).2 ha⟩
      (fun he => (mem_sdiff.mp he).2 ha)
  exact L.inner_lower h m ⟨hs,hn,i,hi,hi'⟩ ha

lemma recover (h : Valid b) (m : Minimal b L.U) : b ∈ internalLabels J L.W :=
  mem_filter.mpr ⟨mem_univ _,(L.complement _ (h.wf.fst_mem b)).mpr m.shore.2.2.1,
    (L.complement _ (h.wf.snd_mem b)).mpr m.shore.2.2.2⟩

lemma total : L.U.card + L.W.card = J.verts.toFinset.card := by
  rw [L.partition,add_comm,card_sdiff_add_card_eq_card L.sub]

lemma smaller : L.graph.verts.toFinset.card < J.verts.toFinset.card := by
  have hn := card_pos.mpr (show L.W.Nonempty from ⟨L.x,L.far⟩)
  rw [L.verts,← L.total]
  omega

end Side
end Gap.Adaptive.Policy
