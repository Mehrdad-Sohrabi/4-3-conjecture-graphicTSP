import Gap.SourceSpreadLaw

/-! Combine a two-site member with arbitrary universal gate rules on
the other members. Only the interior of the designated member changes,
by giving every old internal edge three labels on its original ends. -/
noncomputable section
namespace Gap.Source.Shared
open Finset Labelled Accounts Missing Assembly Spread
open scoped Classical
variable {V E K : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype K] [DecidableEq K] {G : SimpleGraph V} {a b : E → V} {S : Finset V}
    {rank : V → ℕ} {budget : ℝ} {owner : V → K} {base : V} {cell root : K → Finset V}

theorem price (h : Shared G a b S rank budget)
    (P : V → Finset (Spread.Label a b S)) (hP : Bundle P (start a b S) (stop a b S)) :
    ∃ (I : Type) (_ : Fintype I) (w : I → ℝ) (B : I → Spread.Label a b S → Bool)
        (m : I → Assembly.Piece V), Law (start a b S) (stop a b S) w B ∧
      Equipped P Sᶜ w B ∧ (∀ i, Local G (start a b S) (stop a b S) S ∅ rank (B i) (m i)) ∧
      ∑ i, w i * (3 * length (m i)) ≤ budget := by
  obtain ⟨I,f,w,B,m,hw,he,hm,hc⟩ := h _ (Spread.restrict hP)
  exact ⟨I × Toss,inferInstance,weight w,law a b S B,fun u => m u.1,full hw,equipped hP he,
    fun u => localize (hm u.1) u.2,(average_cost w (fun i => 3 * length (m i))).le.trans hc⟩

theorem combine {k₀ : K} {cost : K → ℝ}
    (hs : Shared G a b (cell k₀) rank (cost k₀))
    (hc : ∀ v k, v ∈ cell k ↔ owner v = k)
    (hr : ∀ k, root k ⊆ {base}) (hr₀ : root k₀ = ∅)
    (hord : ∀ k, ∀ v ∈ cell k, ∀ w ∈ cell k, rank v = rank w)
    (h : ∀ k, k ≠ k₀ → GateCan G (start a b (cell k₀)) (stop a b (cell k₀))
      (cell k) (root k) rank (cost k)) :
    ∃ t, Tour G t ∧ 3 * length t ≤ ∑ k, cost k := by
  let A := start a b (cell k₀)
  let D := stop a b (cell k₀)
  have requests (k : K) :
      ∃ P : V → Finset (Spread.Label a b (cell k₀)), Bundle P A D ∧ (k ≠ k₀ →
        ∀ {I : Type} [Fintype I] (w : I → ℝ) (B : I → Spread.Label a b (cell k₀) → Bool),
          SiteLaw A D (cell k) w B → Equipped P (cell k) w B →
          ∃ M : I → Assembly.Piece V, (∀ i, Local G A D (cell k) (root k) rank (B i) (M i)) ∧
          ∑ i, w i * (3 * length (M i)) ≤ cost k) := by
    by_cases hk : k = k₀
    · exact ⟨fun _ => ∅,fun v hv => by simp at hv,fun hn => (hn hk).elim⟩
    obtain ⟨P,hP,hm⟩ := h k hk
    exact ⟨P,hP,fun _ => @hm⟩
  choose P hP hM using requests
  let Q (v : V) := P (owner v) v
  have hQ : Bundle Q A D := fun v => hP (owner v) v
  obtain ⟨I,inst,p,B,m,hl,he,hm,hc₀⟩ := hs.price Q hQ
  have all_cells (k : K) : ∃ M : I → Assembly.Piece V,
      (∀ i, Local G A D (cell k) (root k) rank (B i) (M i)) ∧
      ∑ i, p i * (3 * length (M i)) ≤ cost k := by
    by_cases hk : k = k₀
    · subst k
      rw [hr₀]
      exact ⟨m,hm,hc₀⟩
    apply hM k hk p B (hl.restrict _)
    have out (v) (hv : v ∈ cell k) : v ∈ (cell k₀)ᶜ :=
      mem_compl.mpr fun hh => hk (((hc _ _).mp hv).symm.trans ((hc _ _).mp hh))
    constructor
    · intro i v hv
      have hh := he.1 i v (out _ hv)
      unfold Q at hh
      rwa [(hc _ _).mp hv] at hh
    intro v hv
    have hh := he.2 v (out _ hv)
    unfold Q at hh
    rwa [(hc _ _).mp hv] at hh
  choose M hloc hcost using all_cells
  let N (i : I) (k : K) := M k i
  have hn : (univ : Finset I).Nonempty := by
    by_contra! hn
    have hp := hl.prob
    simp [hn] at hp
  obtain ⟨i,_,hi⟩ := exists_min_image univ (fun i => 3 * length (total (N i))) hn
  refine ⟨_,Accounts.combine hc hr hord (hl.even i) (N i) (fun k => hloc k i),?_⟩
  calc
    _ = (∑ j, p j) * (3 * length (total (N i))) := by rw [hl.prob,one_mul]
    _ ≤ ∑ j, p j * (3 * length (total (N j))) := by
      rw [sum_mul]
      exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hi _ hj) (hl.pos j)
    _ = ∑ k, ∑ j, p j * (3 * length (N j k)) := by
      simp only [sum_length,mul_sum]
      exact sum_comm
    _ ≤ _ := sum_le_sum fun k _ => hcost k

end Gap.Source.Shared
