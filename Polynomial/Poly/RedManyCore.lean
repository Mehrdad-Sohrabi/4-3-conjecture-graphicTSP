import Poly.RedManyHub

/-! # Suppression with three prescribed thin vertices in a subcubic graph -/
namespace Poly.CycleRun
open GraphicTSP Poly.Cut Finset Poly.Suppress Poly.Coupling.Source
variable {H G : MGraph} {p q r v : ℕ}

theorem many_hub (hw : H.WF) (hb : Strong H 2) (hd : ∀ x ∈ H.verts, H.deg x ≤ 3)
    (dp : H.deg p = 2) (dq : H.deg q = 2) (dr : H.deg r = 2)
    (mp : p ∈ H.verts) (mq : q ∈ H.verts) (mr : r ∈ H.verts)
    (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) :
    let J := star (core H [p,q,r]) (fresh H) p q r
    Kernel J ∧ Block J {p,q,r} := by
  let T := [p,q,r]
  let P (L : MGraph) := Body L ∧ (∀ i ∈ T, L.deg i = 2) ∧
      (∀ i ∈ T, i ∈ L.verts) ∧ L.verts ⊆ H.verts
  have hp : P H := by
    refine ⟨⟨hw,hb,hd,order_of_two hw mp mq pq⟩,
      ?_,?_,List.Subset.refl _⟩
    · simp [T,dp,dq,dr]
    simp [T,mp,mq,mr]
  let L := core H T
  have hh : P L := by
    apply preserve (P:=P) hp
    rintro J v ⟨hj,hj',hi,hs⟩ s
    refine ⟨hj.step s,?_,?_,fun _ he => hs (s.mem_erase.mp he).1⟩
    · intro x hx
      rw [s.retain_degree hj.wf (s.mem_erase.mpr ⟨hi x hx,fun he => s.free (he ▸ hx)⟩),hj' x hx]
    intro x hx
    exact s.mem_erase.mpr ⟨hi x hx,fun he => s.free (he ▸ hx)⟩
  obtain ⟨hl,hd',hm,hs⟩ := hh
  have ht : {p,q,r} ⊆ L.verts.toFinset := by
    intro i hi
    exact List.mem_toFinset.mpr (hm i (by simpa [T] using hi))
  have hn : 3 ≤ L.card := by
    have a := card_le_card ht
    rw [List.toFinset_card_of_nodup hl.wf.nodup] at a
    simpa [pq,pr,qr,MGraph.card] using a
  refine hub_many hl.wf hl.strong ht pq pr qr
    (fun i hi => hd' i (by simpa [T] using hi)) ?_ (fun h => fresh_out H (hs h))
  intro i hi he
  have h₁ : 2 ≤ L.deg i := hl.low hi
  have h₂ : L.deg i ≤ 3 := hl.high i hi
  change L.deg i = 3
  by_contra hx
  have h₃ : L.deg i = 2 := by omega
  have sm : Smooth L T i := hl.smooth hi h₃ (by simpa [T] using he) hn
  exact List.ne_nil_of_mem (can.mpr sm) (finished hw T)
end Poly.CycleRun
