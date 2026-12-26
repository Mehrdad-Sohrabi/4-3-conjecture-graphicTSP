import Gap.SourceBasicPair

/-! Undoing the contraction. The three lost incidences are the only
possible contributors to the parity at vertices within the shore.
Each is odd with probability two thirds. -/
noncomputable section
namespace Gap.Source.Minimal
open Finset Slots Shore Blocks Replacement
open scoped Classical
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]
    {G : SimpleGraph V} {p x i j : V} {S : Finset V}
    {M : Outer S → Outer S → ℕ} {b : Bool}

def load (G : SimpleGraph V) (S : Finset V) (x : V) (b : Bool)
    (M : Outer S → Outer S → ℕ) (i : ↥S) :=
  deg (restore G S M) i.val + if x = i.val then b.toNat else 0

theorem row (hm : Physical (graph G S) M) (i : ↥S) :
    deg (restore G S M) i.val = ∑ j ∈ outside G S i.val, M none (proj S j) := by
  have hi := (proj_eq S _).mpr i.property
  unfold deg
  rw [← sum_filter_of_ne (s:=univ) (f:=restore G S M i.val)
    (p:=fun j => G.Adj i.val j ∧ j ∉ S) (by
      intro j _ hj
      by_contra hh
      apply hj
      by_cases he : G.Adj i.val j
      · have hv := (proj_eq S _).mpr (by tauto : j ∈ S)
        simp [restore,hi,hv,hm.supp none none (by simp)]
      simp [restore,he])]
  have he : univ.filter (fun j => G.Adj i.val j ∧ j ∉ S) = outside G S i.val := by
    ext; simp [outside]
  rw [he]
  apply sum_congr rfl
  intro j hj
  simp [restore,mem_neigh.mp (mem_inter.mp hj).1,hi]

variable (h : Minimal G p x S)
include h

theorem unmarked (hm : Physical (graph G S) M) (i : ↥S)
    (hi : i ∉ marks G p x S) : load G S x b M i = 0 := by
  have hn := h.inside i.property
  have ho : lost G p x S i.val ≠ 1 := fun he => hi (mem_filter.mpr ⟨mem_univ _,he⟩)
  have he : lost G p x S i.val = 0 := by omega
  simp only [lost,h.away,ne_of_mem_of_not_mem i.property h.away,
    false_and,false_or,not_false_eq_true,and_true] at he
  have hx : i.val ≠ x := by intro hh;simp [hh] at he
  rw [ite_eq_right hx,add_zero,card_eq_zero] at he
  simp [load,row hm,he,hx.symm]

theorem total_load (hm : Pattern (graph G S) (proj S p) (proj S x) b M) :
    Even (∑ k, load G S x b M (h.mark k)) := by
  have hi : univ.image h.mark = marks G p x S := by ext; simp [marks,h.mark_mem]
  have he : (∑ k, load G S x b M (h.mark k)) = ∑ j : ↥S, load G S x b M j := by
    rw [← sum_image h.mark_inj.injOn,hi]
    apply sum_subset (subset_univ _)
    exact fun i _ hn => h.unmarked hm.toPhysical i hn
  rw [he]
  have ht := h.row_total hm.toPhysical
  have hu : (∑ i : ↥S, load G S x b M i) =
      ∑ i ∈ S, (deg (restore G S M) i + if x = i then b.toNat else 0) := by
    simpa only [attach_eq_univ] using!
      sum_attach S (fun i => deg (restore G S M) i + if x = i then b.toNat else 0)
  rw [hu,sum_add_distrib,ht]
  have hh := hm.odd none
  rw [Nat.odd_iff] at hh
  rw [Nat.even_iff]
  have hp := h.away
  rw [eq_comm (a:=none), eq_comm (a:=none),proj_eq,proj_eq] at hh
  by_cases hx : x ∈ S <;> cases b <;> simp [hp,hx] at hh ⊢ <;> omega

theorem marginal {w : I → ℝ} {D : I → Bool} {m : I → Outer S → Outer S → ℕ}
    (hb : (∑ i, if D i then w i else 0) = 2/3)
    (hm : ∀ i, Pattern (graph G S) (proj S p) (proj S x) (D i) (m i))
    (ho : ∀ u v, (graph G S).Adj u v → (∑ i, if Odd (m i u v) then w i else 0) = 2/3)
    (k : Fin 3) : (∑ i, if Odd (load G S x (D i) (m i) (h.mark k)) then w i else 0) = 2/3 := by
  let j := h.mark k
  have hs := (proj_eq S _).mpr j.property
  have he : lost G p x S j.val = 1 := h.mark_eq k
  simp only [lost,h.away,ne_of_mem_of_not_mem j.property h.away,
    false_and,false_or,not_false_eq_true,and_true] at he
  by_cases hx : j.val = x
  · rw [ite_eq_left hx] at he
    have hh : outside G S j.val = ∅ := card_eq_zero.mp (by omega)
    refine Eq.trans ?_ hb
    apply sum_congr rfl
    intro i _
    change (if Odd (load G S x (D i) (m i) j) then _ else _) = _
    cases hD : D i <;> norm_num [load,row (hm i).toPhysical,hh,hx.symm]
  rw [ite_eq_right hx,add_zero] at he
  obtain ⟨v,hv⟩ := card_eq_one.mp he
  have hv' : v ∈ outside G S j.val := by rw [hv];simp
  obtain ⟨h₁,h₂⟩ := mem_inter.mp hv'
  have ha := (survives (mem_compl.mp h₂) (mem_neigh.mp h₁).symm).symm
  rw [hs] at ha
  refine Eq.trans ?_ (ho _ _ ha)
  apply sum_congr rfl
  intro i _
  change (if Odd (load G S x (D i) (m i) j) then _ else _) = _
  simp [load,row (hm i).toPhysical,hv,Ne.symm hx]

end Gap.Source.Minimal
