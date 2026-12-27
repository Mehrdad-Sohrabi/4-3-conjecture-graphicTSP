import Poly.SuppressKernel

/-! # Adding a hub at three thin vertices of a suppressed bridgeless graph -/
namespace Poly.CycleRun
open GraphicTSP Poly.Cut Finset Poly.Suppress Poly.Coupling.Source
variable {H G : MGraph} {p q r v : ℕ}

lemma separated (hw : H.WF) (hb : Strong H 2) {A : Finset ℕ}
    {x y : ℕ} (hx : x ∈ H.verts) (hy : y ∈ H.verts) (ha : x ∈ A) (hc : y ∉ A) :
    2 ≤ (delta H A).card := by
  have he : delta H A = delta H (H.verts.toFinset ∩ A) := by
    ext e
    simp only [boundary,mem_inter,List.mem_toFinset,hw.fst_mem,hw.snd_mem,true_and]
  rw [he]
  exact hb _ ⟨inter_subset_left,⟨x,mem_inter.mpr ⟨List.mem_toFinset.mpr hx,ha⟩⟩,
    y,hy,fun h => hc (mem_inter.mp h).2⟩

def Pins (H : MGraph) (p q r : ℕ) :=
  H.verts.toFinset = {p,q,r} ∧ p ≠ q ∧ p ≠ r ∧ q ≠ r

theorem hub (hw : H.WF) (hb : Strong H 2) (hp : Pins H p q r)
    (hd : ∀ x ∈ H.verts, H.deg x = 2) (hv : v ∉ H.verts) :
    Kernel (star H v p q r) ∧ Block (star H v p q r) {p,q,r} := by
  obtain ⟨h,pq,pr,qr⟩ := hp
  have mp : p ∈ H.verts := List.mem_toFinset.mp (by rw [h];simp)
  have mq : q ∈ H.verts := List.mem_toFinset.mp (by rw [h];simp)
  have mr : r ∈ H.verts := List.mem_toFinset.mp (by rw [h];simp)
  have pv : p ≠ v := fun e => hv (e ▸ mp)
  have qv : q ≠ v := fun e => hv (e ▸ mq)
  have rv : r ≠ v := fun e => hv (e ▸ mr)
  have hm (x) : x ∈ (star H v p q r).verts ↔ x = v ∨ x = p ∨ x = q ∨ x = r := by
    change x ∈ v::H.verts ↔ _
    rw [List.mem_cons,← List.mem_toFinset,h,mem_insert,mem_insert,mem_singleton]
  have wf : (star H v p q r).WF := by
    refine ⟨List.nodup_cons.mpr ⟨hv,hw.1⟩,?_⟩
    intro e he
    simp only [Coupling.Source.star,List.mem_cons] at he
    rcases he with rfl|rfl|rfl|he
    · exact ⟨(hm p).mpr (by simp),(hm v).mpr (by simp),pv⟩
    · exact ⟨(hm q).mpr (by simp),(hm v).mpr (by simp),qv⟩
    · exact ⟨(hm r).mpr (by simp),(hm v).mpr (by simp),rv⟩
    exact ⟨List.mem_cons_of_mem _ (hw.2 _ he).1,List.mem_cons_of_mem _ (hw.2 _ he).2.1,
      (hw.2 _ he).2.2⟩
  have eq (A) : (delta (star H v p q r) A).card =
      fee A (p,v) + (fee A (q,v) + (fee A (r,v) + (delta H A).card)) := by
    simp [delta_cost,cost,Coupling.Source.star]
  have cubic : (star H v p q r).IsCubic := by
    intro x hx
    rw [← delta_singleton wf,eq,delta_singleton hw]
    rcases (hm x).mp hx with rfl|rfl|rfl|rfl
    · have h₀ : H.deg x = 0 := by
        unfold MGraph.deg
        apply card_eq_zero.mpr
        apply eq_empty_iff_forall_notMem.mpr
        intro e he
        rcases (mem_filter.mp he).2 with he|he
        · exact hv (he ▸ hw.fst_mem e)
        exact hv (he ▸ hw.snd_mem e)
      simp [fee,pv,qv,rv,h₀]
    · simp [fee,hd _ mp,pq.symm,pr.symm,pv.symm]
    · simp [fee,hd _ mq,pq,qr.symm,qv.symm]
    · simp [fee,hd _ mr,pr,qr,rv.symm]
  have bound (A : Finset ℕ) (x : ℕ) (hx : x ∈ H.verts) (y : ℕ) (hy : y ∈ H.verts)
      (ha : x ∈ A) (hc : y ∉ A) : 3 ≤ (delta (star H v p q r) A).card := by
    have hh := separated hw hb hx hy ha hc
    rw [eq]
    rw [← List.mem_toFinset,h,mem_insert,mem_insert,mem_singleton] at hx hy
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
        exact le_trans (by decide : 2 ≤ 3) (bound A a ha b hb' ha' hn)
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
  · intro x hx;exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp (h.symm ▸ hx)))
  intro A x hx y hy
  rw [← h] at hx hy
  exact bound A x (List.mem_toFinset.mp hx) y (List.mem_toFinset.mp hy)

end Poly.CycleRun
