import Gap.AccountsGates

/-! # Subdividing an account along a chain of subpieces

The common law survives every level of the construction. Each original
edge can change direction within its parent piece, and a stem test is
registered at the unique child containing its physical vertex. -/
namespace Gap.Accounts
open Finset Labelled Missing Assembly Circle.Stem
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : SimpleGraph V} {a b : E → V} {rank : V → ℕ} {S R H : Finset V}
  {s t : V}

variable {K : Type} [Fintype K] [DecidableEq K] {cell root : K → Finset V}
  {owner : V → K} {f : V → ℕ} {A D : E → V} {cost : ℝ}

theorem GateCan.reorient (hf : Flip a b A D S)
    (h : GateCan G A D S R rank cost) : GateCan G a b S R rank cost := by
  have hr : Flip A D a b S := by intro e; specialize hf e; grind
  have hi (v : V) : inc A D v = inc a b v := by
    ext e
    simp only [inc,mem_filter,mem_univ,true_and]
    specialize hf e
    grind
  have hs (e : E) : A e ∈ S ↔ a e ∈ S := by specialize hf e; grind
  obtain ⟨P,hP,h⟩ := h
  refine ⟨P,fun v hv => ⟨by rw [← hi]; exact (hP v hv).1,hr.safe (hP v hv).2⟩,?_⟩
  intro I inst p B hw hh
  have law : SiteLaw A D S p B :=
    ⟨hw.pos,hw.prob,fun i v => by rw [hi]; exact hw.even i v,fun e he => hw.marginal _ ((hs e).mp he)⟩
  obtain ⟨M,hm,hc⟩ := h p B law hh
  refine ⟨M,fun i => ⟨(hm i).symm,(hm i).host,?_,(hm i).escape⟩,hc⟩
  intro v
  simpa only [bill,hi,hs] using (hm i).parity v

omit [DecidableEq E] in
theorem subcombine (hc : ∀ v k, v ∈ cell k ↔ v ∈ S ∧ owner v = k)
    (hr : ∀ k, root k ⊆ R)
    (hord : ∀ k, ∀ v ∈ cell k, ∀ w ∈ cell k, f v = f w)
    (hout : ∀ v ∈ S, ∀ w ∉ S, f w < f v → rank w < rank v)
    {C : E → Bool} (M : K → Piece V) (h : ∀ k, Local G a b (cell k) (root k) f C (M k)) :
    Local G a b S R rank C (total M) := by
  refine ⟨fun i j => sum_congr rfl fun k _ => (h k).symm i j,
    fun i j hij => sum_eq_zero fun k _ => (h k).host i j hij,?_,?_⟩
  · intro v
    have hs : (∑ k, bill a b (cell k) C v) = bill a b S C v := by
      simp only [bill,card_filter,hc]
      rw [sum_comm]
      apply sum_congr rfl
      intro e _
      by_cases he : a e ∈ S <;> cases C e <;> simp [he]
    have hp := even_sum (s:=univ) _ (fun k _ => (h k).parity v)
    rw [sum_add_distrib,hs] at hp
    unfold deg total
    rw [sum_comm]
    exact hp
  intro T hT ht hd
  obtain ⟨v,hv,hmin⟩ := exists_min_image T f ht
  let k := owner v
  have hvk := (hc v k).mpr ⟨hT hv,rfl⟩
  obtain ⟨i,hi,j,hj,hij,hdown⟩ := (h k).escape (T ∩ cell k) inter_subset_right
    ⟨v,mem_inter.mpr ⟨hv,hvk⟩⟩ (Disjoint.mono inter_subset_left (hr k) hd)
  have hi' := (mem_inter.mp hi).1
  have hlow : f j < f i → j ∉ T := fun hl hh =>
    hl.not_ge ((hord k _ (mem_inter.mp hi).2 v hvk).le.trans (hmin _ hh))
  refine ⟨i,hi',j,?_,sum_pos' (fun _ _ => Nat.zero_le _) ⟨k,mem_univ _,hij⟩,?_⟩
  · exact hdown.elim (fun hmem h' => hj (mem_inter.mpr ⟨h',hmem⟩)) hlow
  by_cases hjs : j ∈ S
  · exact .inl hjs
  exact .inr (hout i (hT hi') j hjs (hdown.resolve_left (fun hh => hjs ((hc _ _).mp hh).1)))

theorem regroup (hc : ∀ v k, v ∈ cell k ↔ v ∈ S ∧ owner v = k)
    (hr : ∀ k, root k ⊆ R)
    (hord : ∀ k, ∀ v ∈ cell k, ∀ w ∈ cell k, f v = f w)
    (hout : ∀ v ∈ S, ∀ w ∉ S, f w < f v → rank w < rank v)
    (price : K → ℝ) (h : ∀ k, GateCan G a b (cell k) (root k) f (price k)) :
    GateCan G a b S R rank (∑ k, price k) := by
  unfold GateCan at h
  choose P hP hM using h
  let Q (v : V) := P (owner v) v
  refine ⟨Q,fun v => hP (owner v) v,?_⟩
  intro I inst p B law hh
  have hit (k : K) : Equipped (P k) (cell k) p B := by
    constructor
    · intro i v hv
      obtain ⟨hv,he⟩ := (hc _ _).mp hv
      rw [← he]
      exact hh.1 i v hv
    intro v hv
    obtain ⟨hv,he⟩ := (hc _ _).mp hv
    rw [← he]
    exact hh.2 v hv
  choose M hloc hcost using fun k => hM k p B (law.shrink (fun v h => ((hc v k).mp h).1)) (hit k)
  let N (i : I) (k : K) := M k i
  refine ⟨fun i => total (N i),fun i => subcombine hc hr hord hout _ (fun k => hloc k i),?_⟩
  simp only [sum_length,mul_sum]
  rw [sum_comm]
  exact sum_le_sum fun k _ => hcost k

end
end Gap.Accounts
