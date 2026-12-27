import Poly.SuppressKernel
/-! # Suppress to a labelled kernel while retaining a protected triple. -/
namespace Poly.Unlock
open Finset GraphicTSP Poly.Cut Poly.Suppress Poly.Coupling.Source

variable {G : MGraph} {p q v : ℕ} {X : Finset ℕ}

structure Marked (G : MGraph) (p q : ℕ) (X : Finset ℕ) : Prop where
  body : Body G
  left : p ∈ G.verts
  right : q ∈ G.verts
  distinct : p ≠ q
  lp : G.deg p = 2
  rq : G.deg q = 2
  lock : Cut.Block (addEdge G p q) X

theorem extra (G : MGraph) (p q : ℕ) (S : Finset ℕ) :
    (delta (addEdge G p q) S).card = fee S (p,q) + (delta G S).card := by
  rw [delta_cost,delta_cost]
  simp [addEdge,cost]

namespace Marked
variable (h : Marked G p q X)
include h

theorem wf : (addEdge G p q).WF := by
  refine ⟨h.body.wf.nodup,?_⟩
  rintro e he
  rcases List.mem_cons.mp he with rfl|he
  · exact ⟨h.left,h.right,h.distinct⟩
  exact h.body.wf.2 _ he

theorem retained (s : Smooth G [p,q] v) {i : ℕ} (hi : i ∈ X) : i ≠ v := by
  intro hh
  subst i
  obtain ⟨j,hj⟩ := card_pos.mp
    ( show 0 < (X.erase v).card by rw [card_erase_of_mem hi]; have := h.lock.large;omega)
  have hx := h.lock.bound {v} v hi j (mem_erase.mp hj).2 (by simp)
    (by simpa using (mem_erase.mp hj).1)
  rw [extra,delta_singleton h.body.wf,s.removed h.body.wf] at hx
  have hv := s.free
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  simp [fee,Ne.symm (show v ≠ p by tauto),Ne.symm (show v ≠ q by tauto)] at hx

theorem step (s : Smooth G [p,q] v) : Marked (Suppress.erase G v) p q X := by
  have hv := s.free
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  have hp : p ∈ (Suppress.erase G v).verts :=
    s.mem_erase.mpr ⟨h.left,Ne.symm (show v ≠ p by tauto)⟩
  have hq : q ∈ (Suppress.erase G v).verts :=
    s.mem_erase.mpr ⟨h.right,Ne.symm (show v ≠ q by tauto)⟩
  refine ⟨h.body.step s,hp,hq,h.distinct,(s.retain_degree h.body.wf hp).trans h.lp,
    (s.retain_degree h.body.wf hq).trans h.rq,h.lock.large,?_,?_⟩
  · intro i hi
    exact List.mem_toFinset.mpr (s.mem_erase.mpr
      ⟨List.mem_toFinset.mp (h.lock.sub hi),h.retained s hi⟩)
  intro A i hi j hj hai haj
  let S := A.erase v
  have heq : delta (addEdge (Suppress.erase G v) p q) A =
      delta (addEdge (Suppress.erase G v) p q) S := by
    have hw : (addEdge (Suppress.erase G v) p q).WF := by
      refine ⟨(s.good h.body.wf).nodup,?_⟩
      intro e he
      rcases List.mem_cons.mp he with rfl|he
      · exact ⟨hp,hq,h.distinct⟩
      exact (s.good h.body.wf).2 _ he
    have he : (addEdge (Suppress.erase G v) p q).verts.toFinset ∩ A =
        (addEdge (Suppress.erase G v) p q).verts.toFinset ∩ S := by
      change (Suppress.erase G v).verts.toFinset ∩ A = (Suppress.erase G v).verts.toFinset ∩ S
      ext w
      simp only [S,mem_inter,mem_erase,List.mem_toFinset,s.mem_erase]
      tauto
    rw [← restrict_delta hw A,he,restrict_delta hw]
  have hi' : i ∈ S := mem_erase.mpr ⟨h.retained s hi,hai⟩
  have hj' : j ∉ S := fun hj' => haj (mem_erase.mp hj').2
  rw [heq,extra]
  rcases s.lift_cut h.body.wf (show v ∉ S by simp [S]) with he|he
  · rw [he,← extra]
    exact h.lock.bound S _ hi _ hj hi' hj'
  have hf : fee S (p,q) = fee (insert v S) (p,q) := by
    simp [fee,Ne.symm (show v ≠ p by tauto),Ne.symm (show v ≠ q by tauto)]
  rw [he,hf,← extra]
  exact h.lock.bound _ _ hi _ hj (mem_insert_of_mem hi') (by simp [h.retained s hj,hj'])

theorem enough : 3 ≤ G.card := by
  have hl := h.lock.large.trans (card_le_card h.lock.sub)
  change 3 ≤ G.verts.toFinset.card at hl
  rw [List.toFinset_card_of_nodup h.body.wf.nodup] at hl
  exact hl

theorem kernel (hf : candidates G [p,q] = []) : Cut.Kernel (addEdge G p q) := by
  refine ⟨h.wf,?_,?_,h.body.order⟩
  · intro i hi
    change i ∈ G.verts at hi
    rw [← delta_singleton h.wf,extra,delta_singleton h.body.wf]
    by_cases h₁ : i = p
    · subst i; simp [fee,h.lp,h.distinct.symm]
    by_cases h₂ : i = q
    · subst i; simp [fee,h.rq,h.distinct]
    have hd : G.deg i = 3 := by
      have hn : G.deg i ≠ 2 := fun hd =>
        List.ne_nil_of_mem (can.mpr (h.body.smooth hi hd
          (by simp [h₁,h₂] : i ∉ [p,q]) h.enough)) hf
      have := h.body.low hi
      have := h.body.high _ hi
      omega
    simp [fee,Ne.symm h₁,Ne.symm h₂,hd]
  intro S hs
  rw [extra]
  exact (h.body.strong _ hs).trans (Nat.le_add_left _ _)

theorem completion :
    Cut.Kernel (addEdge (core G [p,q]) p q) ∧ Cut.Block (addEdge (core G [p,q]) p q) X := by
  have hd : Marked (core G [p,q]) p q X :=
    preserve (P:=fun H => Marked H p q X) h _ (fun _ _ g s => g.step s)
  exact ⟨hd.kernel (finished h.body.wf [p,q]),hd.lock⟩

end Marked
end Poly.Unlock
