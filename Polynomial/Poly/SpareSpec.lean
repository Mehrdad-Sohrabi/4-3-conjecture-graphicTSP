import Poly.Spare
namespace Poly.Spare
open GraphicTSP GraphicTSP.Matching GraphicTSP.PolyTime Gap.Adaptive
variable {G : MGraph} {b : G.Edge} {z c : ℕ} {s t : List ℕ}

theorem spare_iff (b : G.Edge) (s : List ℕ) (i : ℕ) :
    i ∈ spares G b.val s ↔
      ∃ e : G.Edge, Crosses G s.toFinset.toList e ∧ e ≠ b ∧ e.val = i := by
  have aux (e : G.Edge) :
      e.val ∈ spares G b.val s ↔ Crosses G s.toFinset.toList e ∧ e ≠ b := by
    simp [spares,MGraph.endsN_eq e.isLt,Crosses,Fin.ext_iff]
    grind
  constructor
  · intro hi
    let e : G.Edge := ⟨i,List.mem_range.mp (List.mem_filter.mp hi).1⟩
    have h := (aux e).mp hi
    exact ⟨e,h.1,h.2,rfl⟩
  · rintro ⟨e,hc,hne,rfl⟩
    exact (aux e).mpr ⟨hc,hne⟩

theorem check_iff (b : G.Edge) (s : List ℕ) (x : List Bool) :
    check G b.val s x ↔ MixedBoundary s.toFinset b (G.edgeSet x) := by
  simp only [check,Bool.and_eq_true,List.any_eq_true,spare_iff,Bool.not_eq_true',
    Bool.eq_false_iff,ne_eq,MixedBoundary,OtherSpare,MGraph.edgeSet,getDB]
  constructor
  · rintro ⟨⟨_,⟨i,h₁,h₂,rfl⟩,hi⟩,_,⟨j,h₃,h₄,rfl⟩,hj⟩
    exact ⟨⟨i,h₁,h₂,hi⟩,j,h₃,h₄,hj⟩
  · rintro ⟨⟨i,h₁,h₂,hi⟩,j,h₃,h₄,hj⟩
    exact ⟨⟨_,⟨i,h₁,h₂,rfl⟩,hi⟩,_,⟨j,h₃,h₄,rfl⟩,hj⟩

theorem mixed_trial (h : G.WF)
    (hex : ∃ M, IsPerfectMatching G M ∧ MixedBoundary s.toFinset b M ∧ MixedBoundary t.toFinset b M) :
    ∃ x, x ∈ pool (G,b.val,s,t) := by
  obtain ⟨M,hM,⟨⟨i,hi,hbi,hMi⟩,⟨j,hj,hbj,hMj⟩⟩,⟨k,hk,hbk,hMk⟩,l,hl,hbl,hMl⟩ := hex
  let p : Force.Constraints := ([i.val,k.val],[j.val,l.val])
  have hw : Force.Well G p := by
    intro a ha
    simp [p] at ha
    rcases ha with rfl|rfl
    · exact i.isLt
    · exact k.isLt
  have hm : Force.Satisfies p M := by
    simp [Force.Satisfies,p,← Fin.ext_iff]
    grind
  have hs := (Force.correct h hw ⟨M,hM,hm⟩).2
  let x := Force.call (G,p)
  refine ⟨x,List.mem_filter.mpr ⟨List.mem_map.mpr ⟨p,?_,rfl⟩,?_⟩⟩
  · simp only [tests,List.mem_flatMap,List.mem_range,List.mem_map]
    exact ⟨i.val,i.isLt,j.val,j.isLt,k.val,k.isLt,l.val,l.isLt,rfl⟩
  · refine Bool.and_eq_true_iff.mpr ⟨(check_iff b s x).mpr ?_,(check_iff b t x).mpr ?_⟩
    · exact ⟨⟨i,hi,hbi,hs.1 i (by simp [p])⟩,j,hj,hbj,hs.2 j (by simp [p])⟩
    · exact ⟨⟨k,hk,hbk,hs.1 k (by simp [p])⟩,l,hl,hbl,hs.2 l (by simp [p])⟩

theorem correct (h : Primitive G) (hs : SimpleStars G)
    (H : InducedRim G s.toFinset) (K : InducedRim G t.toFinset)
    (hd : Disjoint s.toFinset t.toFinset) (hb : Joins b z c) (hz : z ∈ s.toFinset)
    (hc : c ∈ t.toFinset) :
    let M := G.edgeSet (pick (G,b.val,s,t))
    IsPerfectMatching G M ∧ MixedBoundary s.toFinset b M ∧ MixedBoundary t.toFinset b M := by
  have hex := H.simultaneous K h hs hd hb hz hc
  obtain ⟨x,hx⟩ := mixed_trial h.wf hex
  have hm : pick (G,b.val,s,t) ∈ pool (G,b.val,s,t) := by
    unfold pick
    cases he : pool (G,b.val,s,t) with
    | nil => simp [he] at hx
    | cons i is => simp
  obtain ⟨hm',hv⟩ := List.mem_filter.mp hm
  obtain ⟨ha,hb'⟩ := Bool.and_eq_true_iff.mp hv
  refine ⟨?_,(check_iff b s _).mp ha,(check_iff b t _).mp hb'⟩
  obtain ⟨p,_,he⟩ := List.mem_map.mp hm'
  obtain ⟨M,hM,_⟩ := hex
  simp only at he
  rw [← he]
  exact Force.perfect h.wf p ⟨M,hM⟩

end Poly.Spare
