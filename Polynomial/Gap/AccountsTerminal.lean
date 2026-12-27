import Gap.AccountsAppend
import Gap.AccountsBody

/-! # The gate rule on the original sites, with arbitrary simultaneous neighbors -/
namespace Gap.Accounts
open Finset Labelled Missing Assembly Circle.Stem
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : SimpleGraph V} {a b : E → V} {rank : V → ℕ} {S R H : Finset V}
  {s t : V}

variable {I : Type} [Fintype I] {p : I → ℝ} {B : I → E → Bool} {r : E → Bool}

lemma append_price (hw : SiteLaw a b S p B) (m : I → Piece ↥S) :
    (∑ i, p i * (3 * length (append a b S r (B i) (m i)))) =
      (∑ i, p i * (3 * length (m i))) + ∑ e ∈ outgoing a b S, price r e := by
  simp_rw [append_length,mul_add]
  rw [sum_add_distrib]
  congr 1
  simp_rw [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun e he => mean_direct p B hw.prob r e (hw.marginal e (mem_filter.mp he).2.1)

theorem terminal (hg : ∀ e, G.Adj (a e) (b e)) (ho : Descends a b S rank)
    (hr : ∃ e ∈ outgoing a b S, r e = true)
    {K : SimpleGraph ↥S} (hhost : ∀ i j : ↥S, K.Adj i j → G.Adj i.val j.val)
    {u w : ↥S} (hne : u ≠ w)
    (he : Safe a b u.val (fun e => decide (e ∈ Missing.inner a b S u.val)))
    (hn : ∀ v ∈ S, v ≠ u.val → v ≠ w.val →
      ¬ Safe a b v (fun e => decide (e ∈ Missing.inner a b S v)))
    {c o : Piece ↥S} (hc : Tour K c) (hop : OpenTour K u w o) :
    GateCan G a b S ∅ rank (length c + 2 * length o + ∑ e ∈ outgoing a b S, price r e) := by
  let J := Missing.inner a b S u.val
  let P (v : V) := if v = u.val then J else ∅
  have hP : Bundle P a b := by
    intro v hv
    by_cases hu : v = u.val
    · subst v
      simp only [P,ite_true]
      exact ⟨filter_subset _ _,he⟩
    simp [P,hu] at hv
  have hJ : J.Nonempty := by
    obtain ⟨e,_,_,_,h,_⟩ := he
    exact ⟨e,of_decide_eq_true h⟩
  refine ⟨P,hP,?_⟩
  intro I inst p B hw hh
  let g (i : I) := flag J (B i)
  have hm : (∑ i, if g i then p i else 0) = 2 / 3 := by
    have hp := hh.2 _ u.property
    simp only [P,ite_true] at hp
    exact hp hJ
  let f (i : I) := state c o (g i)
  refine ⟨fun i => append a b S r (B i) (f i),?_,?_⟩
  · intro i
    have hq := parity_two (fun e => (hg e).ne) (hw.even i) (Subtype.val_injective.ne hne) hn
    have hmark (v : ↥S) : Odd (marks a b S (B i) v.val) ↔ g i = true ∧ (v = u ∨ v = w) := by
      rw [hq]
      simp only [Subtype.val_inj]
      rfl
    obtain ⟨hs,hk,hv,hconn⟩ := gate_state hc hop (g i) (fun v => marks a b S (B i) v.val) hmark
    exact append_local hg ho hr hs (fun x y h => hk x y (mt (hhost x y) h)) hv hconn
  rw [append_price hw f]
  apply le_of_eq
  congr 1
  have hval : (∑ i, p i * (3 * length (f i))) =
      (∑ i, p i) * (3 * length c) +
        (∑ i, if g i then p i else 0) * (3 * (length o - length c)) := by
    rw [sum_mul,sum_mul,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by cases h : g i <;> simp [f,state,h]; ring
  rw [hval,hw.prob,hm]
  ring

theorem GateCan.mono {x y : ℝ} (h : GateCan G a b S R rank x) (hx : x ≤ y) :
    GateCan G a b S R rank y := by
  obtain ⟨P,hl,h⟩ := h
  refine ⟨P,hl,?_⟩
  intro I inst p C hw hh
  obtain ⟨M,hm,hM⟩ := h p C hw hh
  exact ⟨M,hm,hM.trans hx⟩

end
end Gap.Accounts
