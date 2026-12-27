import Gap.EarLayerRate

/-! # The blockwise tour bound, with charges only at ring members -/
noncomputable section
namespace Gap.Cover
open Finset Ear Ear.Wiring Links Labelled Contraction Accounts
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
   {C : Cover G} {X : Wiring C.packing G} {r : C.Piece}

lemma layer_root (h : X.outs r = ∅) (v : V) (hv : v ∈ fiber r) :
    GateCan G X.a X.b (fiber r) {v} X.level
      (base r + 2 * (C.allowance r + ringCharge (C:=C) r r : ℕ) - 4) := by
  apply GateCan.mono (X.root_price _ h _ hv)
  have hl : X.extra r ≤ C.allowance r + ringCharge (C:=C) r r := by
    unfold extra
    rw [h,card_empty]
    by_cases ho : C.Ordinary r
    · rw [ite_eq_left ho];omega
    by_cases hp : Contraction.Plain r
    · rw [ite_eq_right ho,ite_eq_left hp]
      split <;> omega
    by_cases hr : C.RingMember r
    · rw [ringCharge,ite_eq_left hr,ite_eq_left rfl]
      split_ifs <;> omega
    have hcl := C.cycle_piece hp hr
    have hh := C.paid_allowance (A:=r) (fun hd => ho ⟨hcl,hd,C.ordinary _ hcl hd⟩)
    split_ifs <;> omega
  rw [add_sub_right_comm]
  gcongr

theorem layer_cost {T : Finset C.Piece} (hs : T ⊆ ({r} : Finset C.Piece)ᶜ)
    (hp : X.Paid T) (d : C.Piece → ℕ)
    (hroot : ∀ v ∈ fiber r, GateCan G X.a X.b (fiber r) {v} X.level
      (base r + 2 * (C.allowance r + d r : ℕ) - 4))
    (h : ∀ k ∉ T, k ≠ r → X.Rate k ∅ (base k + 2 * (C.allowance k + d k : ℕ))) :
    ∃ t, Tour G t ∧ 3 * length t ≤ 4 * ((Fintype.card V : ℝ) - 1) +
      2 * (C.defect + ∑ k, d k : ℕ) := by
  have ha : ∑ k : C.Piece, C.allowance k = C.defect := by
    convert C.total_allowance using 2
    ext x; simp
  rw [← ha,← sum_add_distrib]
  obtain ⟨v,hv⟩ := Contraction.onto C.packing r
  refine X.combine_rates r hp (fun hm => mem_compl.mp (hs hm) (mem_singleton_self _)) v
    (fun k => C.allowance k + d k) ?_
  intro k hk
  by_cases he : k = r
  · subst k
    rw [ite_eq_left rfl,ite_eq_left rfl]
    exact .inl (hroot v (mem_fiber.mpr hv))
  rw [ite_eq_right he,ite_eq_right he,sub_zero]
  exact h k hk he

theorem layer_tour (C : Cover G) (hg : TwoConnected G) (hn : 3 ≤ Fintype.card V) (r : C.Piece) :
    ∃ t, Tour G t ∧ 3 * length t ≤ 4 * ((Fintype.card V : ℝ) - 1) +
      2 * (C.defect + ∑ k, ringCharge (C:=C) r k : ℕ) := by
  obtain ⟨X,h₀,T,hs,hp,h⟩ := C.layered hg hn r
  exact layer_cost hs hp (ringCharge (C:=C) r) (layer_root h₀)
    (fun k hk he => (h _ (by simpa using he) hk).layer_rate hg he)

theorem layer_ringless (C : Cover G) (hg : TwoConnected G) (hn : 3 ≤ Fintype.card V)
    (hr : C.Ringless) :
    ∃ t, Tour G t ∧ 3 * length t ≤ 4 * ((Fintype.card V : ℝ) - 1) + 2 * C.defect := by
  obtain ⟨i⟩ := (hg.connected hn).nonempty
  have hz (k : C.Piece) : ringCharge (C:=C) (C.owner i) k = 0 := ite_eq_right (C.no_ring hr k)
  simpa only [hz,sum_const_zero,add_zero] using C.layer_tour hg hn (C.owner i)

end Gap.Cover
