import Poly.SortedDescent

/-! # Prices from a canonical layout and a physical bundle table -/
namespace Poly.Layout.Physical
open GraphicTSP GraphicTSP.Input Finset Gap Gap.Ear Gap.Contraction Gap.Missing Gap.Accounts
open Poly.Outer.Direct Poly.Layout Poly.Repair
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : Cover G} {X : Wiring C.packing G}
    {d : Trim.Record} {s : Script}

theorem paid (hd : Trim.Recorded d C)
    (z : Outer.Encoding (first X) (second X) s.1.1) (hz : ∀ i, z.name i = i.val)
    {P : Fin n → Finset X.Wire} (hq : Outer.Requests z s.1.2 P)
    (hb : Bundle P X.a X.b)
    {v : Fin n} {roots : C.Piece → Finset (Fin n)} {price : C.Piece → ℝ}
    (hr : ∀ k, roots k ⊆ {v})
    (hm : ∀ k, Mode d s.2 X k (roots k) (price k) P)
    (hc : ∑ k, price k ≤ 4 * ((n : ℝ) - 1) + 2 * C.defect) :
    Bounds C (switched (ofSimpleGraph G) (compile d s)) := by
  have h := order_independent X
  have hl (e) : first X e ≠ second X e := by
    have hn := (X.physical e).ne
    rcases h e with ⟨ha,hb⟩|⟨ha,hb⟩ <;> rw [ha,hb]
    · exact hn
    exact hn.symm
  have hu := hq.bundle hl (h.bundled hb) (h.robust X.expanded)
  have hL := h.symm.law hu.accounts
  have ho (k : C.Piece) (i : Fin n) (hi : i ∈ fiber k) (j : Fin n) (hj : j ∈ fiber k) :
      X.level i = X.level j := by
    unfold Wiring.level
    rw [mem_fiber.mp hi,mem_fiber.mp hj]
  obtain ⟨t,hM,hp,hs⟩ := Outer.Direct.assemble (owner:=part C.packing) (fun _ _ => mem_fiber)
    hr ho hL hu.positive (fun k => hu.equipped (fiber k)) (fun k => (hm k).valid)
  refine ⟨_,inferInstance,_,t,hL.pos,hL.prob,hM,?_,hs.trans hc⟩
  intro i
  apply switched_supports (z:=compile d s) z hz (descent hd hz s.2) i
  refine Reflects.flip ?_ (hp i)
  intro e
  exact (h.symm e).imp_right fun he => ⟨he.1,he.2,mem_univ _,mem_univ _⟩

end Poly.Layout.Physical
