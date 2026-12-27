import Gap.JoinTour
import Gap.EarGuardCorner

/-! # Four-cycle with arbitrary prescribed boundary parity -/
noncomputable section
namespace Gap.Circle
open Finset Labelled
open scoped Classical

lemma four_cost (B : Fin 4 → Bool) : length (physical (ordinary B)) ≤ 4 := by
  rw [ordinary_cost]
  have le : min (zeros B).card (4 - (zeros B).card) ≤ 2 := by omega
  split
  · have hl : ((min (zeros B).card (4 - (zeros B).card) : ℕ):ℝ) ≤ 2 := by exact_mod_cast le
    push_cast at hl ⊢
    linarith
  · rename_i h
    rw [← select_card,not_nonempty_iff_eq_empty.mp h]
    norm_num

lemma four_pattern (d : Fin 4 → ℕ) (he : Even (∑ i, d i)) :
    ∃ B : Fin 4 → Bool, ∀ i, Even (deg (physical (ordinary B)) i + d i) := by
  let f (i : Fin 4) := if i = 0 then d 0 else if i = 1 then d 0 + d 1 else if i = 2 then d 3 else 0
  let B (i) := decide (Odd (f i))
  have h₁ (i) : (if B i then 1 else 0 : ℕ) = f i % 2 := by
    simp only [B,decide_eq_true_eq,Nat.odd_iff]
    split <;> omega
  rw [Fin.sum_univ_four,Nat.even_iff] at he
  refine ⟨B,fun i => ?_⟩
  have hh := ordinary_matches (by decide : 2 ≤ 4) B i
  rw [inc_pair,card_filter,sum_insert (by simpa using prev_ne (by decide : 2 ≤ 4) i),
    sum_singleton,h₁,h₁] at hh
  rw [Nat.even_iff,Nat.add_mod,hh]
  have z₀ : (finRotate 4).symm 0 = 3 := by decide
  have z₁ : (finRotate 4).symm 1 = 0 := by decide
  have z₂ : (finRotate 4).symm 2 = 1 := by decide
  have z₃ : (finRotate 4).symm 3 = 2 := by decide
  fin_cases i <;> simp [f,z₀,z₁,z₂,z₃] <;> omega

end Gap.Circle


namespace Gap.Ear.Wiring
open Finset Links Labelled Accounts Contraction Missing Circle Assembly
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {C : Cover G} (X : Wiring C.packing G) {k : C.Piece}

lemma quartet (h : C.PaidFour k) :
    (fiber k).card = 4 ∧ ∃ e : Fin 4 ≃ ↥(fiber k), ∀ i, G.Adj (e i).val (e (finRotate 4 i)).val := by
  obtain ⟨v,a,b,c,he,h₁,h₂,h₃,h₄,h₅,h₆,hv,ha,hb,hc,_⟩ := h
  have hn : (fiber k).card = 4 := by simp [he,h₁,h₂,h₃,h₄,h₅,h₆]
  let g (i : Fin 4) := if i = 0 then v else if i = 1 then a else if i = 2 then b else c
  have hg (i) : g i ∈ fiber k := by rw [he];unfold g;split_ifs <;> simp
  let f (i) : ↥(fiber k) := ⟨g i,hg i⟩
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_surjective_and_card]
    refine ⟨?_,by rw [Fintype.card_fin,Fintype.card_coe,hn]⟩
    rintro ⟨x,hx⟩
    rw [he,mem_insert,mem_insert,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact ⟨0,Subtype.ext (by simp [f,g])⟩
    · exact ⟨1,Subtype.ext (by simp [f,g])⟩
    · exact ⟨2,Subtype.ext (by simp [f,g])⟩
    · exact ⟨3,Subtype.ext (by simp [f,g])⟩
  refine ⟨hn,Equiv.ofBijective f hf,fun i => ?_⟩
  change G.Adj (g i) (g (finRotate 4 i))
  have z₀ : finRotate 4 0 = 1 := by decide
  have z₁ : finRotate 4 1 = 2 := by decide
  have z₂ : finRotate 4 2 = 3 := by decide
  have z₃ : finRotate 4 3 = 0 := by decide
  fin_cases i <;> simp [z₀,z₁,z₂,z₃,g,hv,ha,hb,hc]

lemma four_state (h : C.PaidFour k) (B : X.Wire → Bool) :
    ∃ m, X.InternalState k B m ∧ length m ≤ 4 := by
  obtain ⟨_,e,he⟩ := quartet h
  let d (i : V) := marks X.a X.b (fiber k) B i
  have heven : Even (∑ i, d (e i).val) := by
    rw [e.sum_comp (fun v : ↥(fiber k) => d v.val)]
    rw [← sum_subtype (fiber k) (p:=fun i => i ∈ fiber k) (fun _ => Iff.rfl)]
    have eq : ∑ i ∈ fiber k, d i = ∑ i, d i := by
      apply sum_subset (subset_univ _)
      intro i _ hi
      have hz : Missing.inner X.a X.b (fiber k) i = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro j hj
        simp only [Missing.inner,inc,mem_filter] at hj
        grind
      simp [d,marks,hz]
    rw [eq]
    exact even_total (fun f => (X.physical f).ne)
  obtain ⟨D,hD⟩ := four_pattern _ heven
  let m := Circle.physical (Circle.ordinary D)
  have hd : Draw ((Wheel.localGraph G k).comap e) m :=
    ⟨matrix_symm _ _ _,Circle.support (G:=(Wheel.localGraph G k).comap e) he _,ordinary_connected _⟩
  refine ⟨_,⟨lift_draw e m hd,?_⟩,by rw [relabel_length];exact four_cost _⟩
  intro i
  rw [relabel_degree]
  simpa only [d,Equiv.apply_symm_apply] using hD (e.symm i)

end Gap.Ear.Wiring

