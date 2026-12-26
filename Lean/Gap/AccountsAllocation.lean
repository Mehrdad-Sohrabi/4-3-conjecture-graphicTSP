import Gap.AccountsStrict

/-! # Combining two-terminal and ordered accounts at arbitrary distinct members -/
namespace Gap.Cover.Augmentation
open Finset Labelled Missing Accounts Contraction Contraction.Plan
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {C : Cover G}
  (H : C.Augmentation) (k : C.Piece)

inductive Price : ℕ → Prop
  | ordinary : Price (H.chargeCount k)
  | degree {e d : Plan.Label H.links} (he : e ∈ H.outs k) (hd : d ∈ H.outs k)
      (hne : a H.links e ≠ a H.links d) (hn : Isolated he hd)
      (ht : (H.inn k (a H.links e)).card = 2) : Price 1
  | path {e d : Plan.Label H.links} (he : e ∈ H.outs k) (hd : d ∈ H.outs k)
      (hne : a H.links e ≠ a H.links d) (hn : Isolated he hd)
      (p : (inside k).Walk (site he) (site hd)) (hp : p.IsPath)
      (hlong : 2 * (fiber k).card < 3 * p.length) : Price 0
  | terminal {e d : Plan.Label H.links} (he : e ∈ H.outs k) (hd : d ∈ H.outs k)
      (hne : a H.links e ≠ a H.links d) (hn : Isolated he hd)
      {c o : Assembly.Piece ↥(fiber k)}
      (hc : Tour (inside k) c) (hop : OpenTour (inside k) (site he) (site hd) o)
      (h : length c + 2 * length o ≤ 4 * ((fiber k).card : ℝ) - 6) : Price 0

lemma admissible (hg : TwoConnected G) {m : ℕ} (h : H.Price k m) :
    H.fitsGate k (H.allowanceCost k m) := by
  cases h with
  | ordinary => exact (show Can _ _ _ _ _ _ _ from H.member_price k hg).gate
  | degree he hd hne hn ht => exact terminal_degree he hd hne hn ht
  | path he hd hne hn p hp hl => exact terminal_path he hd hne hn p hp hl
  | terminal he hd hne hn hc ho hs =>
    apply states he hd hne hn hc ho
    rwa [Fintype.card_coe,Nat.cast_zero,mul_zero,add_zero]

theorem allocate (hg : TwoConnected G) (m : C.Piece → ℕ) (h : ∀ k, H.Price k (m k)) :
    ∃ t, Tour G t ∧ 3 * length t ≤
      4 * ((Fintype.card V : ℝ) - 1) + 2 * (∑ k, m k : ℕ) := by
  obtain ⟨t,ht,h⟩ := H.combine_gates _ (fun k => H.admissible k hg (h k))
  simp only [allowanceCost,sum_sub_distrib,sum_add_distrib,← mul_sum,← Nat.cast_sum,
    Contraction.total,sum_ite_eq',mem_univ,ite_true] at h
  exact ⟨_,ht,by linarith⟩

theorem exact_round (hg : TwoConnected G) (m : C.Piece → ℕ)
    (h : ∀ k, H.Price k (m k)) (hc : ∑ k, m k ≤ C.defect) :
    ∃ t, Tour G t ∧ 3 * length t ≤ 4 * ((Fintype.card V : ℝ) - 1) + 2 * C.defect := by
  obtain ⟨t,ht,h₁⟩ := H.allocate hg m h
  have hh : ((∑ k, m k : ℕ) : ℝ) ≤ C.defect := by exact_mod_cast hc
  exact ⟨_,ht,by linarith⟩

end
end Gap.Cover.Augmentation
