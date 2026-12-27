import Poly.PlainSpokes

namespace Poly.Plain
open Poly.Layout Poly.Pathway Poly.Trim GraphicTSP GraphicTSP.Input Gap Gap.Contraction Gap.Ear Finset
open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
    {s t : List ℕ} {o x : C.Piece} {f : Frame} {hint : Layout.Pair}
variable {q : ↥(partSet d C f.2.1)} {a b : Layout.Edges d C f.1 f.2.1} {j : Job}


theorem distinct_exists (h : Recorded d C) (hf : Dispatch.Framed hint d C o x s f)
    (hk : partSet d C f.2.1 = partSet d C f.1)
    (ha : ∀ i ∈ partSet d C f.1, Adequate (C.mixed i)) :
    ∃ j, j ∈ distinct (work G d f) := by
  obtain ⟨g,hg,_⟩ := hf.center
  let q : ↥(partSet d C f.2.1) := ⟨x,by rw [hk];exact in_decode.mpr hf.starts⟩
  obtain ⟨a,b,hj,hn⟩ := any_distinct (model h hf) Contraction.loopless hg hf.proper
    (C.mixed q.val) (ha _ (hg.sub q.property))
  exact ⟨_,List.mem_filter.mpr ⟨hj.1,(separate_iff h hj).mpr hn⟩⟩

theorem third_row (h : Recorded d C) (hf : Dispatch.Framed hint d C o x s f)
    (hk : partSet d C f.2.1 = partSet d C f.1)
    (ht : Three (C.mixed q.val)) (hj : Found hint d C f q a b)
    (hn : (C.mixed q.val).port a.val ≠ (C.mixed q.val).port b.val) :
    ∃ c : Layout.Edges d C f.1 f.2.1,
      Dispatch.edgeCode hint d C f.1 f.2.1 (some c) =
        (thirds (work G d f) (keyJob hint d C f q a b)).headD default ∧
      hits C.exterior q.val c.val ∧ (C.mixed q.val).port c.val ≠ (C.mixed q.val).port a.val ∧
      (C.mixed q.val).port c.val ≠ (C.mixed q.val).port b.val := by
  obtain ⟨c,hc,hd⟩ := third_hit (a:=a) (b:=b) hk ht hn
  have ho := (apart_iff h hj ((spot_iff c).mp hc)).mpr hd
  let l := thirds (work G d f) (keyJob hint d C f q a b)
  have he : Dispatch.edgeCode hint d C f.1 f.2.1 (some c) ∈ l :=
    List.mem_filter.mpr ⟨(near_ok (model h hf) (Option.some_ne_none q)).mpr ⟨c,rfl,hc⟩,ho⟩
  have hh : l.headD default ∈ l := head_witness _ ⟨_,he⟩
  obtain ⟨h₁,h₂⟩ := List.mem_filter.mp hh
  obtain ⟨z,hz,ht⟩ := (near_ok (model h hf) (Option.some_ne_none q)).mp h₁
  have hs := (spot_iff z).mp ht
  rw [← hz] at h₂
  exact ⟨z,hz,hs,(apart_iff h hj hs).mp h₂⟩

theorem spoke_choice (h : Recorded d C) (hf : Dispatch.Framed hint d C o x s f)
    (hk : partSet d C f.2.1 = partSet d C f.1)
    (ht : ∀ i ∈ partSet d C f.1, Three (C.mixed i))
    (hn : (partSet d C f.1).card = 1)
    (hj : j ∈ distinct (work G d f)) :
    Answer hint d C f (asSpokes (work G d f) j) := by
  obtain ⟨hm,hp⟩ := List.mem_filter.mp hj
  obtain ⟨q,a,b,rfl,ha⟩ := find_job h hf hm
  obtain ⟨A,h₁,h₂,_⟩ := course h hf ha
  have he : partSet d C f.1 = {q.val} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr (A.sub q.property))
      (by rw [hn,card_singleton])).symm
  have hr := ht _ (A.sub q.property)
  have hne := (separate_iff h ha).mp hp
  obtain ⟨c,hc,hs,hd⟩ := third_row h hf hk hr ha hne
  obtain ⟨hz,hw,hu,ho⟩ := promote (c:=c) (R:=C.mixed q.val) A h₁ h₂ he
    ((spot_iff _).mp ha.2.1) ((spot_iff _).mp ha.2.2) hs hne hd
  refine .inr ⟨q.val,_,he,hk,hr,hz,hw,hu,ho,rfl,rfl,rfl,?_⟩
  intro e
  simp only [asSpokes,← hc,mem_insert,mem_singleton]
  change (e = c.val ∨ e = a.val ∨ e = b.val) ↔ code e ∈ [code a.val,code b.val,code c.val]
  rw [List.mem_cons,List.mem_cons,List.mem_singleton,code_inj.eq_iff,code_inj.eq_iff,
    code_inj.eq_iff,or_comm (a:=e = c.val),or_assoc]

end Poly.Plain
