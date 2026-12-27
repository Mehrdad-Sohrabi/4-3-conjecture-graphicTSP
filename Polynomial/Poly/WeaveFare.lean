import Poly.WeaveRun

/-! # Accounting for the reserve on actual labelled exits -/
namespace Poly.Weave.Hybrid
open Poly.Block Poly.Block.Matrix Poly.Repair Poly.Trim Poly.Layout GraphicTSP GraphicTSP.Input
open GraphicTSP.Search GraphicTSP.PolyTime Turing.MultiTapeTM ComputableInPolyTime
open Gap Gap.Ear Gap.Contraction Finset
open scoped Classical
attribute [local instance 2500] SetLike.instFintype
variable {n : ℕ} {G : SimpleGraph (Fin n)} {d : Record} {C : Cover G}
  {k r : C.Piece} {X : Wiring C.packing G} {w : Layout.Dispatch.Solution}
open Poly.Layout.Physical Poly.Layout.Dispatch Poly.Outer.Direct Poly.Kernel
open Gap.Labelled Gap.Assembly Gap.Accounts

variable {P : Fin n → Finset X.Wire} {u : Station}

theorem outlet_label {e : X.Wire} (he : e ∈ X.outs k) :
    ∃ a ∈ leaving X k, e = .inr a := by
  obtain ⟨_,ha,hb⟩ := mem_filter.mp he
  rcases e with e|e
  · have hh : part C.packing (X.a (.inl e)) = part C.packing (X.b (.inl e)) :=
      (Gap.Contraction.internal.mp e.property.1).2
    exact (hb (mem_fiber.mpr (hh.symm.trans (mem_fiber.mp ha)))).elim
  exact ⟨e,mem_filter.mpr ⟨mem_univ _,ha⟩,rfl⟩

theorem out_card (X : Wiring C.packing G) (k : C.Piece) :
    (leaving X k).card = (X.outs k).card := by
  refine card_bij (fun e _ => Sum.inr e) ?_ ?_ ?_
  · intro e he
    have ha := (mem_filter.mp he).2
    exact mem_filter.mpr ⟨mem_univ _,ha,
      fun hb => X.unequal e ((mem_fiber.mp ha).trans (mem_fiber.mp hb).symm)⟩
  · exact fun _ _ _ _ he => Sum.inr.inj he
  intro e he
  obtain ⟨a,ha,rfl⟩ := outlet_label he
  exact ⟨a,ha,rfl⟩

variable {I : Type} [Fintype I] {p : I → ℝ} {r : I → Common}
  {B : I → X.Wire → Bool} {v : Fin n}

theorem fare (hz : Accounts.Law X.a X.b p B)
    (hh : ∀ i a, (P a).card = 2 → ∃ e ∈ P a, B i e = true)
    (hx : ∀ i, Tracks X (fun e => B i (.inr e)) (r i).2.2)
    (hv : ∀ i, (r i).1 = v.val)
    (hs : elems n u.1.1.verts = fiber k)
    (ho : v ∉ fiber k → X.Outlet k) :
    ∑ i, p i * (3 * ((pay (r i) u).length : ℝ)) ≤
      2*((X.outs k).card : ℝ) + (if v ∉ fiber k ∧ ¬ Held X P k then 2 else 0) := by
  have hm (e : ↥X.labels) :
      (∑ i, if B i (.inr e) then p i else 0) = 2/3 := hz.marginal (.inr e)
  rw [← out_card]
  split
  next h =>
    exact reserve_mean (u:=u) (r:=r) hx hs hz.pos hz.prob hm
      (card_pos.mp (by rw [out_card];exact (ho h.1).2))
  next h =>
    have he (i) : pay (r i) u = outgoing (r i) u.1.1.verts := by
      unfold pay
      dsimp only
      refine ite_eq_right ?_
      intro ha
      obtain ⟨hb,hd⟩ := (Bool.and_eq_true _ _).mp ha
      have hn : v ∉ fiber k := by
        intro hv'
        have hmem : (r i).1 ∈ u.1.1.verts := by
          rw [hv]
          exact mem_elems.mp (hs.symm ▸ hv')
        simp [hmem] at hd
      have held : Held X P k := of_not_not (fun ht => h ⟨hn,ht⟩)
      obtain ⟨a,_,hc,ha⟩ := held
      obtain ⟨e,he,hb'⟩ := hh i a hc
      obtain ⟨f,hf,rfl⟩ := outlet_label (ha he)
      have hp : 0 < (outgoing (r i) u.1.1.verts).length := by
        rw [out_count hx hs]
        exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨_,hf,by simp [hb']⟩
      simp [List.isEmpty_iff.mp hb] at hp
    simp only [he,add_zero]
    exact (out_mean (r:=r) (u:=u) hx hs hm).le

end Poly.Weave.Hybrid
