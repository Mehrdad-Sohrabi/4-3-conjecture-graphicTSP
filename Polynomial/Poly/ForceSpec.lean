import Poly.Force
namespace Poly.Force
open GraphicTSP GraphicTSP.Matching Finset
open scoped Classical
variable {G : MGraph} {c : Constraints}

theorem perfect (h : G.WF) (c : Constraints) (hx : ∃ M, IsPerfectMatching G M) :
    IsPerfectMatching G (G.edgeSet (call (G,c))) :=
  (edmondsAlg_isCertPMAlgBin.spec (c:=price G c) h (by simp [price]) hx).1

theorem correct (h : G.WF) (hw : Well G c)
    (hx : ∃ M, IsPerfectMatching G M ∧ Satisfies c M) :
    IsPerfectMatching G (G.edgeSet (call (G,c))) ∧ Satisfies c (G.edgeSet (call (G,c))) := by
  obtain ⟨M,hm,hs⟩ := hx
  obtain ⟨ht,hmin⟩ := edmondsAlg_isCertPMAlgBin.spec (c:=price G c)
    h (by simp [price]) ⟨M,hm⟩
  have he : G.weight (price G c) M = 0 := by
    apply sum_eq_zero
    intro e hmem
    rw [price_at,ite_eq_right (avoids h hw hm hs e (mem_filter.mp hmem).2)]
  have hzero : G.weight (price G c) (G.edgeSet (call (G,c))) = 0 :=
    Nat.eq_zero_of_le_zero ((hmin M hm).trans_eq he)
  refine ⟨ht,accepted h ht ?_⟩
  intro e he' hh
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (f:=fun i : G.Edge => (price G c).getD i.val 0)
    (fun _ _ => Nat.zero_le _)).mp hzero e (mem_filter.mpr ⟨mem_univ _,he'⟩)
  rw [price_at,ite_eq_left hh] at hi
  contradiction

end Poly.Force
