import Poly.PlainAnswer

namespace Poly.Plain
open Poly.Layout Poly.Pathway Poly.Trim GraphicTSP GraphicTSP.Input Gap Gap.Contraction Gap.Ear Finset
open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
    {s t : List ℕ} {o x : C.Piece} {f : Frame} {hint : Layout.Pair}
variable {q : ↥(partSet d C f.2.1)} {a b : Layout.Edges d C f.1 f.2.1} {j : Job}

theorem direct_mem (h : Recorded d C) (hj : Found hint d C f q a b)
    (hc : Direct q (C.mixed q.val) a b) :
    keyJob hint d C f q a b ∈ single (work G d f) := by
  apply List.mem_filter.mpr
  simp only [Bool.and_eq_true,Bool.or_eq_true]
  refine ⟨hj.1,(separate_iff h hj).mpr hc.1,?_⟩
  rcases hc with ⟨hn,hc|hc|⟨w,hw⟩⟩
  · exact .inl ((instant_iff h hj hn).mpr (.inl hc))
  · exact .inl ((instant_iff h hj hn).mpr (.inr hc))
  right
  rw [Bool.not_eq_true',List.isEmpty_eq_false_iff]
  exact
    (List.ne_nil_of_mem ((spares_iff h hj w).mpr hw))

theorem paid (h : Recorded d C) (hf : Dispatch.Framed hint d C o x s f)
    (hj : j ∈ single (work G d f)) :
    Answer hint d C f (asCourse (work G d f) j (reserve (work G d f) j)) := by
  obtain ⟨hm,hp⟩ := List.mem_filter.mp hj
  obtain ⟨q,a,b,rfl,ha⟩ := find_job h hf hm
  simp only [Bool.and_eq_true,Bool.or_eq_true] at hp
  obtain ⟨hn,hb⟩ := hp
  have hne := (separate_iff h ha).mp hn
  obtain ⟨A,h₁,h₂,ht⟩ := course h hf ha
  refine .inl ⟨q,A,rfl,ht,.inr ⟨?_,?_⟩⟩
  · rwa [h₁,h₂]
  dsimp only [asCourse,reserve]
  split
  · rename_i he
    left
    rw [h₁,h₂]
    exact ⟨rfl,(instant_iff h ha hne).mp he⟩
  rename_i he
  have hn' := hb.resolve_left he
  rw [Bool.not_eq_true'] at hn'
  let l := spares (work G d f) (keyJob hint d C f q a b)
  have hl : l.headD (0,0) ∈ l :=
    head_witness _ (List.length_pos_iff_exists_mem.mp
      (List.length_pos_iff.mpr (List.isEmpty_eq_false_iff.mp hn')))
  obtain ⟨w,hw⟩ := (in_exterior h).mp (List.mem_filter.mp hl).1
  have hs := (spares_iff h ha w).mp (hw.symm ▸ hl)
  right
  rw [h₁,h₂]
  exact ⟨w,hw.symm,hs.2.2.1,hs.2.2.2,spare_joins A.sub hs⟩

theorem missed (h : Recorded d C) (hf : Dispatch.Framed hint d C o x s f)
    (ha : ∀ i ∈ partSet d C f.1, Adequate (C.mixed i))
    (hm : single (work G d f) = []) :
    partSet d C f.2.1 = partSet d C f.1 ∧ ∀ i ∈ partSet d C f.1, Three (C.mixed i) := by
  obtain ⟨g,hg,_⟩ := hf.center
  apply unlucky hg
  rintro ⟨q,hq⟩
  obtain ⟨a,b,hj,hd⟩ := lucky (model h hf) Contraction.loopless hg hf.proper
    (C.mixed q.val) (ha _ (hg.sub q.property)) hq
  exact (List.ne_nil_of_mem (direct_mem h hj hd)) hm

end Poly.Plain
