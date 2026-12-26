import Gap.JoinFour
import Gap.SourceOffsitePair
import Gap.EarLayerTour

/-! # Combining the sharp local prices on a forest-active wiring -/
noncomputable section
namespace Gap.Ear.Wiring
open Finset Links Labelled Accounts Contraction Missing Assembly
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {C : Cover G} {X : Wiring C.packing G} {k r : C.Piece}


theorem exceptional_price (h : C.Exceptional k) (hd : X.Down k) (hl : 1 ≤ (X.outs k).card)
    (hu : (X.outs k).card ≤ 2) : X.pay k (base k + 2 * C.allowance k) := by
  have hc := (C.exceptional_cycle h).1
  have h₄ := (quartet hc).1
  have hb := C.exceptional_allowance h
  obtain ⟨r,hr,hprice⟩ := X.reserve (card_pos.mp hl)
  refine ⟨fun _ => ∅,by simp [Bundle],?_⟩
  intro I inst p B hw _
  choose m hm hh using fun i => X.four_state hc (B i)
  refine ⟨fun i => Accounts.append X.a X.b (fiber k) r (B i) (m i),?_,?_⟩
  · intro i
    have h := (hm i).draw
    exact append_local X.physical hd hr h.symm h.supp (hm i).parity h.cuts
  rw [append_price hw m,hprice]
  have hm : ∑ i, p i * (3 * length (m i)) ≤ 12 := by
    apply le_trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hh i) (by norm_num : (0:ℝ) ≤ 3)) (hw.pos i))
    rw [← sum_mul,hw.prob]
    norm_num
  rw [base,h₄]
  have h₁ : (1:ℝ) ≤ C.allowance k := by exact_mod_cast hb
  have h₂ : ((X.outs k).card:ℝ) ≤ 2 := by exact_mod_cast hu
  push_cast
  linarith

lemma mix_root (h : X.ForestActive) (h₀ : X.outs r = ∅) (v : V) (hv : v ∈ fiber r) :
    X.MixRate r {v} (base r + 2 * C.allowance r - 4) := by
  by_cases hr : C.RingMember r ∧ C.allowance r = 0
  · have hn : ¬C.Exceptional r := fun he => by have := C.exceptional_allowance he;omega
    simpa [hr.2] using (X.root_ring hr.1 hn hv (h.closed hr.2 h₀) h₀).mix
  have hz : ringCharge (C:=C) r r = 0 := by
    unfold ringCharge
    by_cases hx : C.RingMember r
    · have hn : C.allowance r ≠ 0 := fun e => hr ⟨hx,e⟩
      rw [ite_eq_left hx,ite_eq_left rfl]
      omega
    exact ite_eq_right hx
  have he := Cover.layer_root h₀ v hv
  rw [hz,add_zero] at he
  exact .inl (.inl he)

lemma ForestActive.outside (h : X.ForestActive) (h₀ : C.allowance k = 0)
    {t : V} (ho : ∀ e ∈ X.outs k, X.a e = t)
    (i : V) (hi : i ∈ fiber k) (hne : i ≠ t) (hc : C.Corner i)
    (hd : (X.insideAt k i).card = 2) : X.Active k i := by
  apply (h.off h₀ i hi hc hd).resolve_left
  intro hx
  obtain ⟨e,he,rfl⟩ := mem_image.mp hx
  exact hne (ho _ he)

end Gap.Ear.Wiring

