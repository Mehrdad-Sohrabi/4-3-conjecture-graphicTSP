import Poly.CycleRunStar

/-! # Suppression retains exactly the three requested vertices of a cycle -/
namespace Poly.CycleRun
open GraphicTSP Poly.Cut Finset Poly.Suppress Poly.Coupling.Source
variable {H G : MGraph} {p q r v : ℕ}

theorem three_hub (hw : H.WF) (hb : Strong H 2) (hd : ∀ x ∈ H.verts, H.deg x = 2)
    (mp : p ∈ H.verts) (mq : q ∈ H.verts) (mr : r ∈ H.verts)
    (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) :
    let J := star (core H [p,q,r]) (fresh H) p q r
    Kernel J ∧ Block J {p,q,r} := by
  let T := [p,q,r]
  let P (L : MGraph) := Body L ∧ (∀ i ∈ L.verts, L.deg i = 2) ∧
      (∀ i ∈ T, i ∈ L.verts) ∧ L.verts ⊆ H.verts
  have hp : P H := by
    refine ⟨⟨hw,hb,fun x hx => (hd x hx).trans_le (by decide),order_of_two hw mp mq pq⟩,
      hd,?_,List.Subset.refl _⟩
    simp [T,mp,mq,mr]
  let L := core H T
  have hh : P L := by
    apply preserve (P:=P) hp
    rintro J v ⟨hj,hj',hi,hs⟩ s
    refine ⟨hj.step s,?_,?_,fun _ he => hs (s.mem_erase.mp he).1⟩
    · intro x hx
      rw [s.retain_degree hj.wf hx,hj' x (s.mem_erase.mp hx).1]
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
  refine hub hl.wf hl.strong ⟨Subset.antisymm ?_ ht,pq,pr,qr⟩ hd' (fun h => fresh_out H (hs h))
  intro i hi
  have hi' := List.mem_toFinset.mp hi
  by_contra he
  have sm : Smooth L T i := hl.smooth hi' (hd' _ hi') (by simpa [T] using he) hn
  exact List.ne_nil_of_mem (can.mpr sm) (finished hw T)
end Poly.CycleRun
