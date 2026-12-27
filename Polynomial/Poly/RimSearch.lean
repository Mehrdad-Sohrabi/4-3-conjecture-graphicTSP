import Poly.RimTime

namespace Poly.Rim
open GraphicTSP Finset
variable {G : MGraph} {a : G.Edge} {d : List ℕ} {u : ℕ}

theorem permitted_at (a : G.Edge) (d : List ℕ) (e : G.Edge) :
    G.edgeSet (permitted G a.val d) e ↔
      e ≠ a ∧ (G.ends e).1 ∉ d.toFinset ∧ (G.ends e).2 ∉ d.toFinset := by
  have hi : e.val < (permitted G a.val d).length := by
    simp [permitted]
  unfold MGraph.edgeSet
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
  simp [permitted,MGraph.endsN_eq e.isLt,Fin.ext_iff,and_assoc]

theorem touch_iff (G : MGraph) (d : List ℕ) (u : ℕ) :
    touch G d u ↔ u ∉ d.toFinset ∧ ∃ v ∈ d.toFinset,
      ∃ f : G.Edge, G.ends f = (u,v) ∨ G.ends f = (v,u) := by
  simp only [touch,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
    Bool.eq_false_iff,ne_eq,List.contains_iff_mem,beq_iff_eq,
    List.any_eq_true,List.mem_toFinset]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · rintro ⟨⟨p,q⟩,hm,h⟩
    obtain ⟨i,hi,he⟩ := List.getElem_of_mem hm
    let f : G.Edge := ⟨i,hi⟩
    rcases h with ⟨rfl,hq⟩|⟨rfl,hp⟩
    · exact ⟨q,hq,f,Or.inl he⟩
    · exact ⟨p,hp,f,Or.inr he⟩
  · rintro ⟨v,hv,f,he⟩
    refine ⟨G.ends f,List.get_mem _ _,?_⟩
    rcases he with he|he <;> simp [he,hv]

theorem step_eq (a : ℕ) (d : List ℕ) (h : d.toFinset ⊆ G.verts.toFinset)
    {i : ℕ} {is : List ℕ} (he : candidates G a d = i :: is) :
    (step (G,a) d).toFinset = insert i d.toFinset := by
  have hi : i ∈ G.verts := (List.mem_filter.mp (show i ∈ candidates G a d by simp [he])).1
  ext j
  simp [step,he]
  have hh : j ∈ d → j ∈ G.verts := by simpa using (show j ∈ d.toFinset → j ∈ G.verts.toFinset from fun hj => h hj)
  grind


theorem route_iff (h : G.WF) (a : G.Edge) (d : List ℕ) :
    route G a.val d ↔
      (G.ends a).1 ∉ d.toFinset ∧ (G.ends a).2 ∉ d.toFinset ∧
      G.Linked (fun e => e ≠ a ∧ (G.ends e).1 ∉ d.toFinset ∧
        (G.ends e).2 ∉ d.toFinset) (G.ends a).1 (G.ends a).2 := by
  have eq : G.edgeSet (permitted G a.val d) =
      fun e => e ≠ a ∧ (G.ends e).1 ∉ d.toFinset ∧ (G.ends e).2 ∉ d.toFinset :=
    funext fun e => propext (permitted_at a d e)
  simp only [route,MGraph.endsN_eq a.isLt,Bool.and_eq_true,Bool.not_eq_true',
    Bool.eq_false_iff,List.contains_iff_mem,MGraph.mem_reachSel h,eq]
  simp [h.fst_mem a,and_assoc]

theorem enlarge {a : ℕ} (hs : d.toFinset ⊆ G.verts.toFinset) :
    d.toFinset ⊆ (step (G,a) d).toFinset ∧ (step (G,a) d).toFinset ⊆ G.verts.toFinset ∧
    (candidates G a d = [] ∨ d.toFinset.card < (step (G,a) d).toFinset.card) := by
  cases he : candidates G a d with
  | nil => simp [step,he,hs]
  | cons i is =>
    have hm := List.mem_filter.mp (show i ∈ candidates G a d by simp [he])
    have hi := (touch_iff G d i).mp (Bool.and_eq_true_iff.mp hm.2).1
    rw [step_eq a d hs he,card_insert_of_notMem hi.1]
    exact ⟨subset_insert _ _,insert_subset (List.mem_toFinset.mpr hm.1) hs,Or.inr (by omega)⟩


theorem exhausted (a : ℕ) (k : ℕ) (hs : d.toFinset ⊆ G.verts.toFinset)
    (hk : G.verts.length ≤ k + d.toFinset.card) :
    candidates G a ((step (G,a))^[k] d) = [] := by
  induction k generalizing d with
  | zero =>
    rcases (enlarge (a:=a) hs).2.2 with h|h
    · exact h
    have hb := (card_le_card (enlarge (a:=a) hs).2.1).trans (List.toFinset_card_le G.verts)
    omega
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    rcases (enlarge (a:=a) hs).2.2 with h|h
    · have he : step (G,a) d = d := by simp [step,h]
      rw [he,Function.iterate_fixed he]
      exact h
    exact ih (enlarge hs).2.1 (by omega)

end Poly.Rim
