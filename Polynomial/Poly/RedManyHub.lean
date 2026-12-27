import Poly.CycleRunStar

namespace Poly.CycleRun
open GraphicTSP Poly.Cut Finset Poly.Suppress Poly.Coupling.Source
variable {H G : MGraph} {p q r v : ℕ}

/-- A hub also works when nonterminal cubic vertices survive. -/
theorem hub_many (hw : H.WF) (hb : Strong H 2) (h : {p,q,r} ⊆ H.verts.toFinset)
    (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r)
    (hd : ∀ x ∈ ({p,q,r} : Finset ℕ), H.deg x = 2)
    (he : ∀ x ∈ H.verts, x ∉ ({p,q,r} : Finset ℕ) → H.deg x = 3)
    (hv : v ∉ H.verts) :
    Kernel (star H v p q r) ∧ Block (star H v p q r) {p,q,r} := by
  have mp : p ∈ H.verts := List.mem_toFinset.mp (h (by simp))
  have mq : q ∈ H.verts := List.mem_toFinset.mp (h (by simp))
  have mr : r ∈ H.verts := List.mem_toFinset.mp (h (by simp))
  have pv : p ≠ v := fun e => hv (e ▸ mp)
  have qv : q ≠ v := fun e => hv (e ▸ mq)
  have rv : r ≠ v := fun e => hv (e ▸ mr)
  have hm (x) : x ∈ (star H v p q r).verts ↔ x = v ∨ x ∈ H.verts := List.mem_cons
  have wf : (star H v p q r).WF := by
    refine ⟨List.nodup_cons.mpr ⟨hv,hw.1⟩,?_⟩
    intro e he
    simp only [Coupling.Source.star,List.mem_cons] at he
    rcases he with rfl|rfl|rfl|he
    · exact ⟨(hm p).mpr (.inr mp),(hm v).mpr (by simp),pv⟩
    · exact ⟨(hm q).mpr (.inr mq),(hm v).mpr (by simp),qv⟩
    · exact ⟨(hm r).mpr (.inr mr),(hm v).mpr (by simp),rv⟩
    exact ⟨List.mem_cons_of_mem _ (hw.2 _ he).1,List.mem_cons_of_mem _ (hw.2 _ he).2.1,
      (hw.2 _ he).2.2⟩
  have eq (A) : (delta (star H v p q r) A).card =
      fee A (p,v) + (fee A (q,v) + (fee A (r,v) + (delta H A).card)) := by
    simp [delta_cost,cost,Coupling.Source.star]
  have cubic : (star H v p q r).IsCubic := by
    intro x hx
    rw [← delta_singleton wf,eq,delta_singleton hw]
    rcases (hm x).mp hx with rfl|hx
    · have h₀ : H.deg x = 0 := by
        unfold MGraph.deg
        apply card_eq_zero.mpr
        apply eq_empty_iff_forall_notMem.mpr
        intro e he
        rcases (mem_filter.mp he).2 with he|he
        · exact hv (he ▸ hw.fst_mem e)
        exact hv (he ▸ hw.snd_mem e)
      simp [fee,pv,qv,rv,h₀]
    have xv : v ≠ x := fun e => hv (e.symm ▸ hx)
    by_cases h₁ : x ∈ ({p,q,r} : Finset ℕ)
    swap
    · have h₂ := he x hx h₁
      simp only [mem_insert,mem_singleton,not_or] at h₁
      simp [fee,h₂,xv,Ne.symm h₁.1,Ne.symm h₁.2.1,Ne.symm h₁.2.2]
    simp only [mem_insert,mem_singleton] at h₁
    rcases h₁ with rfl|rfl|rfl
    · simp [fee,hd x (by simp),pq.symm,pr.symm,pv.symm]
    · simp [fee,hd x (by simp),pq,qr.symm,qv.symm]
    · simp [fee,hd x (by simp),pr,qr,rv.symm]
  have bound (A : Finset ℕ) (x : ℕ) (hx : x ∈ ({p,q,r} : Finset ℕ)) (y : ℕ) (hy : y ∈ ({p,q,r} : Finset ℕ))
      (ha : x ∈ A) (hc : y ∉ A) : 3 ≤ (delta (star H v p q r) A).card := by
    have hh := separated hw hb (List.mem_toFinset.mp (h hx)) (List.mem_toFinset.mp (h hy)) ha hc
    rw [eq]
    simp only [mem_insert,mem_singleton] at hx hy
    have hs : fee A (p,v) = 1 ∨ fee A (q,v) = 1 ∨ fee A (r,v) = 1 := by
      simp only [fee,ite_eq_right_iff]
      grind
    omega
  have strong : Strong (star H v p q r) 2 := by
    rintro A ⟨hsub,⟨x,hx⟩,y,hy,hny⟩
    by_cases h₁ : ∃ a ∈ H.verts, a ∈ A
    · obtain ⟨a,ha,ha'⟩ := h₁
      by_cases h₂ : ∃ b ∈ H.verts, b ∉ A
      · obtain ⟨b,hb',hn⟩ := h₂
        have ht := separated hw hb ha hb' ha' hn
        rw [eq];omega
      push Not at h₂
      have hn : v ∉ A := (List.mem_cons.mp hy).elim (fun h => h ▸ hny) (fun h => (hny (h₂ _ h)).elim)
      rw [eq];simp [fee,hn,h₂ p mp,h₂ q mq,h₂ r mr] <;> omega
    push Not at h₁
    have hv' : v ∈ A := (List.mem_cons.mp (List.mem_toFinset.mp (hsub hx))).elim
      (fun h => h ▸ hx) (fun h => (h₁ _ h hx).elim)
    rw [eq];simp [fee,hv',h₁ p mp,h₁ q mq,h₁ r mr] <;> omega
  refine ⟨⟨wf,cubic,strong,order_of_two wf (List.mem_cons_of_mem _ mp)
    List.mem_cons_self pv⟩,?_,?_,?_⟩
  · simp [pq,pr,qr]
  · intro x hx;exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp (h hx)))
  exact bound
end Poly.CycleRun
