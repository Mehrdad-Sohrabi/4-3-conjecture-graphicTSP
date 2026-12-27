import Poly.DispatchPaths

/-! # Retired names, heights, and labels computed by the ordinary ear routine -/
namespace Poly.Layout.Dispatch
open Trim Gap Gap.Contraction Gap.Links GraphicTSP Finset Gap.Ear
open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {d : Record}
    {s t : List ℕ} {hint : Pair} {q : ↥(partSet d C t)}
    {side : Edge C.packing G → Bool}
    {A : Course C.exterior (partSet d C s) (partSet d C t) side q}
    {w : Plain.Output}

theorem token_match (h : Recorded d C) (i : ↥(partSet d C t)) (z : Points d C t) :
    token d C t z = token d C t (some (some i)) ↔ z = some (some i) := by
  cases z with
  | none =>
    change 0 = name d C i.val + 2 ↔ _
    simp
  | some j =>
    exact (tag_inj h t).eq_iff.trans Option.some_inj.symm

theorem run_rank (h : Recorded d C) (hq : w.1 = name d C q.val + 2)
    (hw : Plain.Runs (edgeCode hint d C s t) A.net (w.2.1,w.2.2.1)) :
    ∀ i ∈ A.used, localRank (emit d w) (name d C i) = A.height i := by
  obtain ⟨hl,hr⟩ := read_both (w:=w) (A:=A) h hw
  intro i hi
  have hi' := A.used_sub hi
  have hlt : name d C i < order d := by
    rw [order_eq h]
    exact (pieces_valid h).2 _ (name_mem h i)
  change ((List.range (order d)).map (earRank w)).getD (name d C i) 0 = _
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range,hlt,
    Option.map_some,Option.getD_some,earRank,hl,hr,hq,Course.height,view_mem hi']
  exact match_rank (token_match h ⟨i,hi'⟩) A.p A.r (some (some q))

theorem run_labels
    (hw : Plain.Runs (edgeCode hint d C s t) A.net (w.2.1,w.2.2.1)) :
    ∀ e, e ∈ A.labels ↔ code e ∈ (emit d w).2.1 := by
  obtain ⟨hl,hr⟩ := hw
  dsimp only at hl hr
  intro e
  change e ∈ A.labels ↔ code e ∈ (w.2.1 ++ w.2.2.1).map Prod.fst
  simp only [hl,hr,Course.labels,mem_image,mem_univ,true_and,List.map_append,
    List.mem_append,List.map_reverse,List.mem_reverse,List.map_map,List.mem_map,
    List.mem_ofFn,Function.comp_apply]
  constructor
  · rintro ⟨(i|i),rfl⟩
    · exact .inl ⟨_,⟨i,rfl⟩,rfl⟩
    exact .inr ⟨_,⟨i,rfl⟩,rfl⟩
  rintro (⟨_,⟨i,rfl⟩,he⟩|⟨_,⟨i,rfl⟩,he⟩)
  · exact ⟨.inl i,code_inj he⟩
  exact ⟨.inr i,code_inj he⟩

theorem used_iff (h : Recorded d C) (i : C.Piece) :
    i ∈ A.used ↔ name d C i + 2 ∈
      (name d C q.val + 2) :: (A.p.map (token d C t) ++ A.r.map (token d C t)) := by
  let y := some (some q)
  let P := token d C t
  have srcs (j : A.Index) : P (Ear.source y A.p A.r j) = name d C (A.tail j) + 2 := by
    change tag d C t (A.start j) = _
    rw [← A.view_tail,view_mem (A.used_sub (A.tail_mem j))]
    rfl
  have targets (j : A.Index) (he : P (Ear.target y A.p A.r j) = name d C i + 2) : i ∈ A.used := by
    change tag d C t (A.stop j) = _ at he
    have hk : A.head j ∈ partSet d C s := by
      by_contra hn
      rw [(A.head_none j).mpr hn] at he
      change 0 = _ + 2 at he
      omega
    have hu := A.head_used j hk
    rw [← A.view_head,view_mem (A.used_sub hu)] at he
    change name d C (A.head j) + 2 = _ at he
    exact (name_inj h (Nat.add_right_cancel he)) ▸ hu
  rw [List.mem_cons,List.mem_append,List.mem_map,List.mem_map]
  constructor
  · intro hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    rw [← srcs j]
    rcases j with j|j
    · rcases src_mem y A.p j with he|he
      · exact .inl (congrArg P he)
      exact .inr (.inl ⟨_,he,rfl⟩)
    rcases src_mem y A.r j with he|he
    · exact .inl (congrArg P he)
    exact .inr (.inr ⟨_,he,rfl⟩)
  rintro (he|⟨x,hx,he⟩|⟨x,hx,he⟩)
  · rw [name_inj h (Nat.add_right_cancel he)]
    exact A.center
  · obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hx
    exact targets (.inl ⟨j,hj⟩) he
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hx
  exact targets (.inr ⟨j,hj⟩) he

theorem run_sites (h : Recorded d C) (hq : w.1 = name d C q.val + 2)
    (hw : Plain.Runs (edgeCode hint d C s t) A.net (w.2.1,w.2.2.1)) :
    partSet d C (emit d w).1 = A.used := by
  obtain ⟨hl,hr⟩ := read_both (w:=w) (A:=A) h hw
  have he : w.2.2.1.isEmpty = false := by
    have hn : w.2.2.1.length = A.r.length := by
      have hh := hw.2
      dsimp only at hh
      rw [hh]
      simp
    have hp := A.turn.right.nonempty
    simp [show w.2.2.1 ≠ [] from List.length_pos_iff.mp (by omega)]
  ext i
  rw [partSet,in_decode,used_iff h]
  change name d C i ∈ sites w ↔ _
  simp only [sites,he,Bool.false_eq_true,ite_false,hl,hr,hq,List.mem_map,List.mem_filter,
    decide_eq_true_eq]
  constructor
  · rintro ⟨x,⟨hx,h2⟩,hx'⟩
    rw [show name d C i + 2 = x by omega]
    exact hx
  exact fun hi => ⟨_,⟨hi,by omega⟩,by omega⟩

end Poly.Layout.Dispatch
