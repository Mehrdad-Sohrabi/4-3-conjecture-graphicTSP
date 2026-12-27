import Poly.UnlockDraft

/-! # Verified weak table distribution for a labelled exterior
For every original label the realized multiplicity is one with
probability two thirds. A separate dummy bit selects the open state.
The joint distribution is retained until the inner site is expanded. -/
namespace Poly.Unlock.Order
open GraphicTSP Finset Poly.Outer Poly.Coupling.Source
open Gap Gap.Links Gap.Labelled Gap.Separation Gap.Terminal
open scoped Classical

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {L : Ends V E} {J : MGraph} (d : Encoding L.a L.b J) {s t : V}

structure Basis (L : Ends V E) (s t : V) : Prop where
  different : s ≠ t
  loopless : ∀ e, L.a e ≠ L.b e
  conn : (Separation.graph L).Connected
  bridge : noBridge L.a L.b
  high : ∀ i, (inc L.a L.b i).card ≤ 3
  source : (inc L.a L.b s).card ≤ 2

def decoded (z : Row) := matrix L.a L.b (mult d z)
def Complies (s t : V) (z : Row) :=
  (z.1 = false → Tour (Separation.graph L) (decoded d z)) ∧
  (z.1 = true → OpenTour (Separation.graph L) s t (decoded d z))

structure Priced (s t : V) : Prop where
  pos : ∀ i, 0 ≤ Kernel.weight (label (base d s t)) i
  total : ∑ i, Kernel.weight (label (base d s t)) i = 1
  open_prob : (∑ i, if (gen (base d s t) i).1 then Kernel.weight (label (base d s t)) i
    else 0) = 2/3
  single : ∀ e, (∑ i, if mult d (gen (base d s t) i) e = 1 then
    Kernel.weight (label (base d s t)) i else 0) = 2/3
  cap : ∀ i e, mult d (gen (base d s t) i) e ≤ 2
  valid : ∀ i, Complies d s t (gen (base d s t) i)
  price : (∑ i, Kernel.weight (label (base d s t)) i *
    (3*Gap.length (decoded d (gen (base d s t) i)))) ≤ 4 * ((Fintype.card V:ℝ) - 1)

theorem pricing (h : Basis L s t) : Priced d s t := by
  obtain ⟨_,hinj,hdown,hup⟩ := Bipolar.bipolar (read d)
    (of_subcubic h.loopless h.conn h.bridge h.high).noCut h.conn h.different
  let f := rank d s t
  let a := A d s t
  let b := B d s t
  have hor (e : E) : L.joins e (a e) (b e) ∧ f (b e) < f (a e) := by
    have hn : f (L.a e) ≠ f (L.b e) := hinj.ne (h.loopless e)
    change L.joins e (if f (L.b e) < f (L.a e) then L.a e else L.b e)
      (if f (L.b e) < f (L.a e) then L.b e else L.a e) ∧ _
    unfold Ends.joins
    by_cases ht : f (L.b e) < f (L.a e)
    · have ha : a e = L.a e := ite_eq_left ht
      have hb : b e = L.b e := ite_eq_left ht
      simp [ha,hb,ht]
    have ha : a e = L.b e := ite_eq_right ht
    have hb : b e = L.a e := ite_eq_right ht
    simp [ha,hb,ht,lt_of_le_of_ne (le_of_not_gt ht) hn]
  have hinc (i : V) : inc a b i = inc L.a L.b i := by
    ext e
    have h := (hor e).1
    unfold Ends.joins at h
    simp only [inc,mem_filter]
    grind
  have hinc' (i : V) : inc (aug a t) (aug b s) i = inc (aug L.a t) (aug L.b s) i := by
    ext e
    simp only [inc,mem_filter,mem_univ,true_and]
    cases e with
    | none => rfl
    | some e =>
      have hh := (hor e).1
      unfold Ends.joins at hh
      simp only [aug]
      grind
  have down (i : V) (hit : i ≠ t) : ∃ e, a e = i := by
    obtain ⟨j,⟨_,e,he⟩,hle⟩ := hdown i hit
    change f j < f i at hle
    obtain ⟨h₁,h₂⟩ := hor e
    unfold Ends.joins at he h₁
    exact ⟨e,by grind⟩
  have up (i : V) (his : i ≠ s) (_ : i ≠ t) : ∃ e, b e = i := by
    obtain ⟨j,⟨_,e,he⟩,hle⟩ := hup i his
    change f i < f j at hle
    obtain ⟨h₁,h₂⟩ := hor e
    unfold Ends.joins at he h₁
    exact ⟨e,by grind⟩
  have hb : noBridge (aug L.a t) (aug L.b s) := by
    have hb' : noBridge a b := by
      intro S e he hn
      have pass {c : E} (hc : c ≠ e) (h : L.a c ∈ S ↔ L.b c ∉ S) :
          ∃ j, j ≠ e ∧ (a j ∈ S ↔ b j ∉ S) := by
        have hj := (hor c).1
        unfold Ends.joins at hj
        exact ⟨c,hc,by grind⟩
      rcases (hor e).1 with h₁|h₁
      · obtain ⟨c,hc,hc'⟩ := h.bridge S e (by rwa [h₁.1]) (by rwa [h₁.2])
        exact pass hc hc'
      obtain ⟨c,hc,hc'⟩ := h.bridge Sᶜ e (by simpa [h₁.1]) (by simpa [h₁.2])
      simp only [mem_compl] at hc'
      exact pass hc (by tauto)
    have hv := noBridge_add a b s t hb' f (fun e => (hor e).2) down
    intro S e he hn
    cases e with
    | none =>
      obtain ⟨j,hj,hj'⟩ := hv S none he hn
      cases j with
      | none => contradiction
      | some j =>
        have hh := (hor j).1
        unfold Ends.joins at hh
        simp only [aug] at hj'
        exact ⟨some j,by simp,by simp only [aug]; grind⟩
    | some e =>
      obtain ⟨j,hj,hj'⟩ := h.bridge S e he hn
      exact ⟨some j,by simpa,hj'⟩
  have hl : ∀ e, aug L.a t e ≠ aug L.b s e := by
    intro e; cases e with
    | none => exact h.different.symm
    | some e => exact h.loopless e
  have hacc := (extend d t s).accounts hl hb
  have hv := (extend d t s).valid hl hb
  let r := base d s t
  let w := Kernel.weight (label r)
  let C := event d s t
  let R := fun e => decide ((exits a (a e)).card = 1)
  have hne (e) : a e ≠ b e := fun he => (hor e).2.ne (congrArg f he.symm)
  obtain ⟨hR,hcov⟩ := reserve_formula a b s t hne f (fun e => (hor e).2)
    (by rw [hinc];exact h.source) (fun i _ => by rw [hinc];exact h.high i) down up
  have hm (e : Option E) : (∑ i, if C i e then w i else 0) = 2/3 := hacc.marginal _
  have hp : ∑ i, w i = 1 := hacc.prob
  have hadj (e) : (Separation.graph L).Adj (a e) (b e) :=
    ⟨hne e,e,(hor e).1⟩
  refine ⟨hacc.pos,hp,?_,?_,?_,?_,?_⟩
  · simp only [gen_bit];exact hm none
  · intro e
    refine Eq.trans ?_ (hm (some e))
    apply sum_congr rfl
    intro i _
    rw [gen_mult]
    change (if copies R (fun e => C i (some e)) e = 1 then w i else 0) = _
    cases he : C i (some e) <;> cases hr : R e <;> simp [copies,he,hr]
  · intro i e
    rw [gen_mult]
    unfold copies
    split_ifs <;> decide
  · intro i
    have hr := realize a b s t hadj f (fun e => (hor e).2) R hcov (C i) (fun v => by
      rw [hinc'];exact hv i v)
    have he (M : E → ℕ) : matrix L.a L.b M = matrix a b M := by
      funext u v
      apply sum_congr rfl
      intro e _
      rcases (hor e).1 with ⟨hx,hy⟩|⟨hx,hy⟩
      · rw [hx,hy]
      rw [hx,hy,add_comm]
    rw [Complies,decoded,gen_mult,he,gen_bit]
    exact hr
  simp only [decoded,matrix_length,mul_sum,gen_mult]
  rw [sum_comm]
  apply le_trans _ hR
  exact le_of_eq (sum_congr rfl fun e _ =>
    mean_price w (fun i e => C i (some e)) hp (fun e => hm (some e)) R e)

end Poly.Unlock.Order
