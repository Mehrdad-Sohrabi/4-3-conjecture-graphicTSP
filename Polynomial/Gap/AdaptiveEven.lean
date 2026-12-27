import Gap.AdaptiveSecond

/-! # Two further sufficient conditions, including even cycles

A common spare two steps from the special edge works irrespective of
the two cycle parities. In the unsubdivided two-terminal case one
movable meeting point already suffices, since the size of the closed
state is even.
-/

namespace Gap.Adaptive
open Finset GraphicTSP GraphicTSP.Matching Terminal
open scoped Classical
noncomputable section

variable {V E X Y : Type} [Fintype V] [DecidableEq V] [Fintype E] {G : SimpleGraph V}
variable {s t : V} {J : MGraph} {φ : E → J.Edge} {A : Variations G t J φ X Y} {b : J.Edge}

/-- A joining label of the two rims yields both mixed statuses. -/
theorem saving_link (h : Primitive J) (hC : Rim A.C b) (hD : Rim A.D b)
    (x : X) (y : Y) (he : (A.C x).spare = (A.D y).spare)
    (hs : Second b (A.C x).spare) : Saving A := by
  obtain ⟨M,hM,hb,hx⟩ := hs.matching h
  exact saving_of_matching A h hM ⟨⟨x,hx⟩,hC.not_all h hM hb⟩
    ⟨⟨y,he ▸ hx⟩,hD.not_all h hM hb⟩

private theorem factor_even (h : Primitive J) {B : J.Edge → Bool}
    (hb : IsPerfectMatching J (fun j => B j = false)) :
    Even (univ.filter (fun j => B j = true)).card := by
  let M (j : J.Edge) := B j = false
  let decM : DecidablePred M := fun e => Classical.propDecidable _
  have hM : IsPerfectMatching J M := hb
  have h₁ := sum_degIn_verts h.wf M
  have h₂ := sum_degIn_verts h.wf (fun _ => True)
  rw [sum_congr rfl (fun v hv => hM v (List.mem_toFinset.mp hv)),sum_const,
    smul_eq_mul,mul_one] at h₁
  rw [sum_congr rfl (fun v hv => (degIn_true v).trans
    (h.cubic v (List.mem_toFinset.mp hv))),sum_const,smul_eq_mul,filter_true] at h₂
  have he : (univ.filter (fun j => B j = true)).card + (univ.filter M).card =
      (univ : Finset J.Edge).card := by
    rw [← card_filter_add_card_filter_not (s := univ) (fun e => B e = true)]
    congr 2; ext j; simp [M]
  exact ⟨(univ.filter M).card,by omega⟩

omit [Fintype V] in
private theorem closed_even (h : Primitive J) (O : Order G t E)
    (he : Function.Bijective (aug φ b)) {B : J.Edge → Bool}
    (hb : IsPerfectMatching J (fun j => B j = false)) (hoff : B b = false) :
    ∃ m : ℕ, O.size φ B = (2 * m : ℕ) := by
  have heven := factor_even h hb
  rw [card_filter,← (Equiv.ofBijective (aug φ b) he).sum_comp,Fintype.sum_option] at heven
  have hbits : Even (univ.filter (fun e => B (φ e) = true)).card := by
    rw [card_filter]
    simp only [Equiv.ofBijective_apply,aug,hoff,Bool.false_eq_true,ite_false,zero_add] at heven
    convert heven using 1
    exact sum_congr rfl (fun i _ => by congr 1)
  obtain ⟨m,hm⟩ := (copies_parity O.reserve (fun e => B (φ e)) univ).mpr hbits
  refine ⟨m,?_⟩
  rw [two_mul,← hm,Nat.cast_sum]
  rfl

/-- With no subdivisions the closed state contains an even number
of selected labels. One positive probability gain now saves two in
the integer numerator, even without a second movable cycle. -/
theorem two_terminal_unsubdivided (h : Primitive J) (ha : TwoCompletion A s b)
    (he : Function.Bijective (aug φ b)) (hC : Rim A.C b) (u : X) (v : Y)
    (hs : Second b (A.C u).spare) :
    ∃ c o, Tour G c ∧ OpenTour G s t o ∧
      length c + 2 * length o ≤ 4 * (Fintype.card V : ℝ) - 6 := by
  obtain ⟨M,hM,hb,hu⟩ := hs.matching h
  obtain ⟨u',hu'⟩ := hC.not_all h hM hb
  obtain ⟨I,inst,p,B,k,hp,hp1,hB,hm,hk,heq⟩ := prescribed_mass h hM
  have hsave : (A.orient u' v).size φ (B k) = (A.orient u v).size φ (B k) - 2 := by
    have h₁ := (heq _).mpr hu
    have h₂ : B k (A.C u').spare = true := by simpa using mt (heq _).mp hu'
    rw [A.size_eq _ (hB k),A.size_eq _ (hB k)]
    simp only [fee,h₁,h₂,ite_true,Bool.false_eq_true,ite_false]
    ring
  let x (i : I) := if i = k then u' else u
  let O (i : I) := A.orient (x i) v
  let L (i : I) := (O i).size φ (B i)
  have hpoint (i : I) : p i * (3 * L i) =
      p i * (3 * (A.orient u v).size φ (B i)) - (if i = k then 6 * p k else 0) := by
    by_cases hi : i = k
    · subst i; simp [L,O,x,hsave]; ring
    · simp [L,O,x,hi]
  obtain ⟨c,o,hc,ho,hle⟩ := best_states p (fun i => B i b) L hp hp1 (hm b)
  rw [sum_congr rfl (fun i _ => hpoint i),sum_sub_distrib,
    (A.orient u v).mean p B hp1 hm,sum_ite_eq',ite_eq_left (mem_univ _),hk] at hle
  refine ⟨(O c).matrix φ (B c),(O o).matrix φ (B o),
    (ha.realize _ _ (hB c)).1 hc,(ha.realize _ _ (hB o)).2 ho,?_⟩
  rw [Order.length_matrix,Order.length_matrix]
  obtain ⟨m,hcm⟩ := closed_even h (O c) he (hB c) hc
  obtain ⟨n,hn⟩ := (O o).size_nat φ (B o)
  unfold L at hle
  rw [hcm,hn,Nat.cast_mul,Nat.cast_ofNat] at hle ⊢
  have hr : (m : ℝ) + n + 2 < 2 * Fintype.card V := by linarith
  have hr' : m + n + 2 < 2 * Fintype.card V := by exact_mod_cast hr
  have hg : (m : ℝ) + n + 3 ≤ 2 * Fintype.card V :=
    by exact_mod_cast (show m + n + 3 ≤ 2 * Fintype.card V by omega)
  linarith

end
end Gap.Adaptive
