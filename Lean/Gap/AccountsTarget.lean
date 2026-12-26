import Gap.AccountsPeak

/-! # Sharpness with many cycles and a second reduction on the positive support -/
namespace Gap
open Finset Contraction Ear Ear.Wiring RingLines Bipolar
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {x : V → V → ℝ}
    (C : Cover G)

/-- A uniform bound over independent sets of unpaid singleton members.
There is no limit on the number of ordinary or paid cycles. -/
def Cover.PeakBound : Prop :=
  ∃ r : C.Piece, ∀ S : Finset C.Piece,
    (∀ k ∈ S, Contraction.Plain k ∧ C.allowance k = 0) →
    (∀ i ∈ S, ∀ j ∈ S, ¬(Contraction.graph C.packing G).Adj i j) →
    S.card + ∑ k, ringCharge (C:=C) r k ≤ 2

theorem Cover.peaks (hg : TwoConnected G) (hn : 3 ≤ Fintype.card V)
    (hb : C.PeakBound) :
    ∃ t, Tour G t ∧ 3 * length t ≤ 4 * (Fintype.card V : ℝ) + 2 * C.defect := by
  obtain ⟨r,hr⟩ := hb
  obtain ⟨X,h⟩ := C.priced_system hg hn r
  have hl := hr X.peakSet (fun _ hi => ⟨(mem_filter.mp hi).2.1,(mem_filter.mp hi).2.2.1⟩)
    (fun _ hi _ hj => X.peaks_apart hi hj)
  obtain ⟨t,ht,hh⟩ := h.bound X
  have hc : ((X.peakSet.card + ∑ k, ringCharge (C:=C) r k : ℕ) : ℝ) ≤ 2 := by exact_mod_cast hl
  simp only [Nat.cast_add] at hc hh
  exact ⟨_,ht,by linarith⟩

lemma Cover.no_ring (hr : C.Ringless) (k : C.Piece) : ¬C.RingMember k := by
  rintro ⟨i,_,hi⟩
  exact hi.ne_empty (hr i)

/-- In the absence of rings the only possible excess is an independent
set of singleton members of allowance zero. -/
theorem Cover.ringless_plain (hg : TwoConnected G) (hn : 3 ≤ Fintype.card V)
    (hr : C.Ringless) (hp : ∀ k, Contraction.Plain k → 1 ≤ C.allowance k) :
    ∃ t, Tour G t ∧ 3 * length t ≤ 4 * ((Fintype.card V : ℝ) - 1) + 2 * C.defect := by
  obtain ⟨v⟩ := (hg.connected hn).nonempty
  obtain ⟨X,h⟩ := C.priced_system hg hn (C.owner v)
  have he : X.peakSet = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro k hk
    have ⟨h₁,h₂,_⟩ := (mem_filter.mp hk).2
    have := hp k h₁
    omega
  have hz (k : C.Piece) : ringCharge (C:=C) (C.owner v) k = 0 := ite_eq_right (C.no_ring hr k)
  simpa only [he,card_empty,hz,sum_const_zero,add_zero] using h.bound X

def PeakClass (G : SimpleGraph V) :=
  MemberClass G ∨ TwoConnected G ∧ ∃ C : Cover G,
    (C.defect : ℝ) ≤ 2 * (LP G - Fintype.card V) ∧ (C.EarBudgeted ∨ C.PeakBound)

theorem peak_ratio : integralityRatio PeakClass = 4/3 := by
  apply integralityRatio_eq
  · intro W _ _ H y hn hy hh
    rcases hh with (hs|⟨hg,C,hd,hb⟩)|⟨hg,C,hd,hb|hb⟩
    · obtain ⟨t,ht,hc⟩ := subcubic_tour (by omega) hy hs
      exact ⟨t,ht,by linarith⟩
    · obtain ⟨t,ht,hc⟩ := hb.tour (by omega) hg
      exact ⟨t,ht,by linarith [hy.LP_le]⟩
    · obtain ⟨t,ht,hc⟩ := hb.tour C hg (by omega)
      exact ⟨t,ht,by linarith [hy.LP_le]⟩
    obtain ⟨t,ht,hc⟩ := C.peaks hg (by omega) hb
    exact ⟨t,ht,by linarith [hy.LP_le]⟩
  intro r hr
  exact Theta.subcubic_lower_bound fun H y hn hy hs => hr H y hn hy (.inl (.inl hs))

end
end Gap
