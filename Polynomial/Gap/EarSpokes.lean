import Gap.EarTriplePrice

/-! # The three direct attachments

A singleton branch has no incoming exterior labels. Its three spoke
bits therefore have even total. If none is present, doubling one edge
keeps attachment and still costs just two.
-/
noncomputable section
namespace Gap.Ear.Wiring
open Finset Labelled Missing Accounts Contraction Assembly
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {M G : SimpleGraph V}
  (X : Wiring M G) {k : Member M} (W : Wheel G k)

lemma spoke_even (h : X.OnlyOut k) (B : X.Wire → Bool)
    (hb : ∀ v, Even ((inc X.a X.b v).filter fun e => B e).card) :
    Even ((X.outs k).filter fun e => B e).card := by
  have ht := cut_parity (fun e => (X.physical e).ne) hb (fiber k)
  have he : (∑ e, ((if X.a e ∈ fiber k then (B e).toNat else 0) +
       (if X.b e ∈ fiber k then (B e).toNat else 0))) =
       ∑ e, 2 * (if X.b e ∈ fiber k then (B e).toNat else 0) +
       ((X.outs k).filter fun e => B e).card := by
    rw [card_filter,outs,outgoing,sum_filter,← sum_add_distrib]
    refine sum_congr rfl ?_
    intro e _
    by_cases hh : X.b e ∈ fiber k
    · cases B e <;> simp [hh,h e hh]
    by_cases ha : X.a e ∈ fiber k <;> cases B e <;> simp [ha,hh]
  rw [he,← mul_sum,Nat.even_add] at ht
  exact ht.mp (even_two_mul _)

lemma spoke_reserve (h : X.OnlyOut k) (h₃ : (X.outs k).card = 3) (B : X.Wire → Bool)
    (hb : ∀ v, Even ((inc X.a X.b v).filter fun e => B e).card) :
    ∃ r : X.Wire → Bool, (∃ e ∈ X.outs k, r e = true) ∧
      (∑ e ∈ X.outs k, (copies r B e : ℝ)) ≤ 2 := by
  by_cases ha : ∃ e ∈ X.outs k, B e = true
  · obtain ⟨d,hd,hd'⟩ := ha
    let r (e) := decide (e = d)
    have he (e) : copies r B e = if B e then 1 else 0 := by
      by_cases hh : e = d
      · subst e; simp [copies,hd']
      simp [copies,r,hh]
    have hs : ((X.outs k).filter fun e => B e).card ≤ 2 := by
      have ht := X.spoke_even h B hb
      have hh := card_filter_le (X.outs k) (fun e => B e = true)
      obtain ⟨n,hn⟩ := ht
      omega
    refine ⟨r,⟨d,hd,by simp [r]⟩,?_⟩
    have hh : (∑ e ∈ X.outs k, copies r B e) ≤ 2 := by simp_rw [he]; rwa [← card_filter]
    exact_mod_cast hh
  push Not at ha
  obtain ⟨d,hd⟩ := card_pos.mp (show 0 < (X.outs k).card by omega)
  let r (e) := decide (e = d)
  have he (e) (h : e ∈ X.outs k) : (copies r B e : ℝ) = if e = d then 2 else 0 := by
    simp [copies,r,ha _ h]
  exact ⟨r,⟨d,hd,by simp [r]⟩,by rw [sum_congr rfl he];simp [hd]⟩

theorem spoke_price (hs : (X.activeSet W).card = 3) (ho : X.Down k) (h : X.OnlyOut k)
    (h₃ : (X.outs k).card = 3) : X.pay k (base k) := by
  refine ⟨_,X.bundle k,?_⟩
  intro I inst p B hw he
  obtain ⟨m,hm,hl⟩ := X.three_price W hs p B hw he
  choose r hr hh using fun i => X.spoke_reserve h h₃ (B i) (hw.even i)
  refine ⟨fun i => Accounts.append X.a X.b (fiber k) (r i) (B i) (m i),?_,?_⟩
  · intro i
    have h := hm i
    exact append_local X.physical ho (hr i) h.draw.symm h.draw.supp h.parity h.draw.cuts
  simp only [append_length,mul_add,sum_add_distrib]
  have hc := sum_le_sum (s:=univ) (fun i _ => mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hh i) (by norm_num : (0:ℝ) ≤ 3)) (hw.pos i))
  rw [← sum_mul,hw.prob] at hc
  unfold outs at hc
  linarith

lemma direct (ht : Three W.rim) (ho : X.Down k) (h : X.OnlyOut k)
    (h₃ : (X.outs k).card = 3)
    (ha : ∃ p a c, p ≠ a ∧ p ≠ c ∧ a ≠ c ∧ Effective X.labels W.rim p ∧
      Effective X.labels W.rim a ∧ Effective X.labels W.rim c) (hm : Subcubic M) :
    X.pay k (base k) := by
  apply X.spoke_price W _ ho h h₃
  obtain ⟨p,a,c,hp,hc,hac,h₁,h₂,h₃⟩ := ha
  have hs : ({p,a,c} : Finset (Fin (fiber k).card)) ⊆ X.activeSet W :=
    insert_subset ((X.active_mem _ _).mpr (X.activate W hm h₁))
      (insert_subset ((X.active_mem _ _).mpr (X.activate W hm h₂))
        (singleton_subset_iff.mpr ((X.active_mem _ _).mpr (X.activate W hm h₃))))
  exact le_antisymm (X.active_bound W ht)
    (le_trans (card_eq_three.mpr ⟨_,_,_,hp,hc,hac,rfl⟩).symm.le (card_le_card hs))

end Gap.Ear.Wiring
