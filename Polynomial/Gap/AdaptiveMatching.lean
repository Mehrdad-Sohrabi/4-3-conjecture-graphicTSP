import Gap.Parity

/-! # Prescribing a matching of mass one sixth

Use Edmonds' certificate from GraphicTSP against the residual point.
In units of fifths the point consists of one copy of every edge and
one more copy of every edge outside the prescribed perfect matching.
The resulting signed weight bound yields a single distribution for
all coordinates by finite-dimensional separation.
-/

namespace Gap.Adaptive
open Finset GraphicTSP GraphicTSP.Matching
open scoped Classical
noncomputable section

/-- On an odd shore either at least five labels cross, or the cut is
a vertex star. This includes complements of singleton shores. -/
structure Primitive (J : MGraph) : Prop where
  wf : J.WF
  cubic : J.IsCubic
  oddCut : ∀ S, IsOddSet J S → 5 ≤ (univ.filter (Crosses J S)).card ∨
    ∃ v ∈ J.verts, ∀ e, Crosses J S e ↔ J.Incident e v

variable {J : MGraph} {M : J.Edge → Prop}

private theorem star (h : Primitive J) (hM : IsPerfectMatching J M)
    (S : List ℕ) {v : ℕ} (hv : v ∈ J.verts)
    (hs : ∀ e, Crosses J S e ↔ J.Incident e v) :
    (univ.filter (Crosses J S)).card = 3 ∧
    ((univ.filter fun e => ¬M e).filter (Crosses J S)).card = 2 := by
  have hi : univ.filter (Crosses J S) = univ.filter fun e => J.Incident e v :=
    filter_congr fun i _ => hs i
  have he : (univ.filter fun e => ¬M e).filter (Crosses J S) =
      univ.filter fun e => ¬M e ∧ J.Incident e v := by
    rw [filter_filter]
    exact filter_congr fun e _ => and_congr_right fun _ => hs e
  rw [hi,he]
  have hsum := TwoThirds.degIn_not_add (K := J) M v
  rw [hM _ hv,h.cubic _ hv] at hsum
  refine ⟨h.cubic _ hv,?_⟩
  have hh : degIn J (fun e => ¬M e) v = 2 := by omega
  rw [← hh,degIn]
  congr 1
  ext e
  simp

/-- Weak duality with the residual matching point. Negative dual
potentials are possible only for singleton shores. -/
theorem residual_dual (h : Primitive J) (hM : IsPerfectMatching J M)
    {c : List ℕ} {π : Cert} (hπ : IsDualFeasible J c π) :
    5 * total π + (J.weight c M : ℚ) ≤ 2 * ∑ e : J.Edge, (c.getD e 0 : ℚ) := by
  let T := univ.filter fun e => ¬M e
  have hload : 5 * total π ≤ (∑ e : J.Edge, load J π e) + ∑ e ∈ T, load J π e := by
    rw [sum_load,sum_load,total,← List.sum_map_mul_left,← List.sum_map_add]
    refine list_sum_map_le π fun p hp => ?_
    obtain ⟨hs,hpos⟩ := hπ.1 p hp
    by_cases hstar : ∃ v ∈ J.verts, ∀ e, Crosses J p.1 e ↔ J.Incident e v
    · obtain ⟨v,hv,hv'⟩ := hstar
      obtain ⟨h₁,h₂⟩ := star h hM p.1 hv hv'
      unfold T
      rw [h₁,h₂]
      norm_num
      linarith
    have hlen : 3 ≤ p.1.length := by
      by_contra hlen
      obtain ⟨v,hv⟩ := eq_singleton_of_isOddSet hs hlen
      exact hstar ⟨v,hs.2.1 _ (by simp [hv]),by rw [hv]; exact crosses_singleton h.wf.fst_ne_snd v⟩
    have hk : (5 : ℚ) ≤ (univ.filter (Crosses J p.1)).card :=
      by exact_mod_cast (h.oddCut p.1 hs).resolve_right hstar
    exact (mul_le_mul_of_nonneg_right hk (hpos hlen)).trans
      (le_add_of_nonneg_right (mul_nonneg (by positivity) (hpos hlen)))
  have h₁ := sum_le_sum (s := univ) (fun e _ => hπ.2 e)
  have h₂ := sum_le_sum (s := T) (fun e _ => hπ.2 e)
  have hpart : (J.weight c M : ℚ) + ∑ e ∈ T, (c.getD e 0 : ℚ) =
      ∑ e : J.Edge, (c.getD e 0 : ℚ) := by
    rw [weight_cast]
    exact sum_filter_add_sum_filter_not univ M _
  linarith

private theorem count (h : Primitive J) (hM : IsPerfectMatching J M) :
    3 * (univ.filter M).card = Fintype.card J.Edge := by
  have h₁ := sum_degIn_verts h.wf M
  have h₂ := sum_degIn_verts h.wf (fun _ => True)
  rw [sum_congr rfl (fun v hv => hM v (List.mem_toFinset.mp hv)),sum_const,
    smul_eq_mul,mul_one] at h₁
  rw [sum_congr rfl (fun v hv => (degIn_true v).trans
    (h.cubic v (List.mem_toFinset.mp hv))),sum_const,smul_eq_mul,filter_true,card_univ] at h₂
  omega

/-- For arbitrary signed rational prices one more matching suffices for
the support-function inequality. -/
theorem residual_weight (h : Primitive J) (hM : IsPerfectMatching J M)
    (w : J.Edge → ℚ) :
    ∃ N, IsPerfectMatching J N ∧
      2 * ∑ e, w e ≤ (∑ e ∈ univ.filter M, w e) + 5 * ∑ e ∈ univ.filter N, w e := by
  obtain ⟨d,hd,hz⟩ := TwoThirds.exists_int_scale w
  choose z hz using hz
  let W := ∑ e, (z e).natAbs
  have hw (e : J.Edge) : z e ≤ W := by
    have h₁ : (z e).natAbs ≤ W := single_le_sum (f := fun e => (z e).natAbs)
      (fun _ _ => Nat.zero_le _) (mem_univ _)
    exact Int.le_natAbs.trans (by exact_mod_cast h₁)
  let c := List.ofFn fun e : J.Edge => ((W : ℤ) - z e).toNat
  have hc : c.length = J.edges.length := by simp [c]
  have he (e : J.Edge) : (c.getD e 0 : ℚ) = W - (d : ℚ) * w e := by
    rw [List.getD_eq_getElem c 0 (by rw [hc]; exact e.isLt)]
    simp only [c,List.getElem_ofFn,Fin.eta]
    rw [← hz]
    exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr (hw e))
  obtain ⟨π,hπ⟩ := edmondsAlg_spec h.wf hc ⟨M,hM⟩
  let N := J.edgeSet (edmondsAlg (J,c))
  have hN : IsPerfectMatching J N := hπ.1
  refine ⟨N,hN,?_⟩
  have hu := residual_dual h hM hπ.2.1
  rw [← hπ.2.2,weight_cast,weight_cast] at hu
  change 5 * (∑ e ∈ univ.filter N, (c.getD e 0 : ℚ)) + _ ≤ _ at hu
  simp only [he,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,← mul_sum] at hu
  have hm : 3 * ((univ.filter M).card : ℚ) = Fintype.card J.Edge := by
    exact_mod_cast count h hM
  have hn : 3 * ((univ.filter N).card : ℚ) = Fintype.card J.Edge := by
    exact_mod_cast count h hN
  apply le_of_mul_le_mul_left _ (show (0 : ℚ) < d by positivity)
  linarith [congrArg (fun x : ℚ => x * W) hm,congrArg (fun x : ℚ => x * W) hn]

/-- A one-sixth atom for M in a distribution of perfect matchings whose
marginals are all one third. We record the complementary two-factor bits. -/
theorem prescribed_mass (h : Primitive J) (hM : IsPerfectMatching J M) :
    ∃ (I : Type) (_ : Fintype I) (p : I → ℝ) (B : I → J.Edge → Bool) (k : I),
      (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧
      (∀ i, IsPerfectMatching J (fun e => B i e = false)) ∧
      (∀ e, (∑ i, if B i e then p i else 0) = 2/3) ∧
      p k = 1/6 ∧ (∀ e, B k e = false ↔ M e) := by
  classical
  let A := {N : J.Edge → Prop // IsPerfectMatching J N}
  let v (N : A) (e : J.Edge) : ℝ := (if M e then 1 else 0) + (if N.val e then 5 else 0)
  let x (_ : J.Edge) : ℝ := 2
  have hd : DenseRange (fun w : J.Edge → ℚ => fun e => (w e : ℝ)) :=
    DenseRange.piMap (f := fun _ : J.Edge => fun q : ℚ => (q : ℝ)) fun _ => Rat.denseRange_cast
  have support (w : J.Edge → ℝ) : ∃ N : A, (∑ e, v N e * w e) ≤ ∑ e, x e * w e := by
    refine hd.induction_on (p := fun w => ∃ N : A,
      (∑ e, v N e * w e) ≤ ∑ e, x e * w e) w ?_ ?_
    · rw [Set.ofPred_exists]
      exact isClosed_iUnion_of_finite fun N =>
        isClosed_le (by fun_prop) (by fun_prop)
    · intro q
      obtain ⟨N,hN,hq⟩ := residual_weight h hM (fun e => -q e)
      refine ⟨⟨N,hN⟩,?_⟩
      have hin := (Rat.cast_le (K := ℝ)).mpr hq
      push_cast at hin
      simp only [sum_neg_distrib,sum_filter] at hin
      simp only [v,x,add_mul,ite_mul,one_mul,zero_mul,sum_add_distrib,← mul_sum]
      rw [show (∑ e, if N e then 5 * (q e : ℝ) else 0) =
        5 * ∑ e, if N e then (q e : ℝ) else 0 by simp [mul_sum,mul_ite]]
      linarith
  have hmem : x ∈ convexHull ℝ (Set.range v) := by
    by_contra hsep
    obtain ⟨f,u,hu,hf⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
      ((Set.finite_range v).isClosed_convexHull ℝ) hsep
    let b := Pi.basisFun ℝ J.Edge
    have key (y : J.Edge → ℝ) : (∑ e, y e * f (b e)) = f y := by
      have ht := congrArg f (b.sum_repr y)
      simpa only [b,map_sum,map_smul,Pi.basisFun_repr,smul_eq_mul] using ht
    obtain ⟨N,hN⟩ := support (fun e => f (b e))
    rw [key,key] at hN
    exact (not_lt_of_ge hN) (hu.trans (hf _ (subset_convexHull ℝ _ ⟨N,rfl⟩)))
  obtain ⟨I,inst,p,z,hp,hs,hz,heq⟩ := mem_convexHull_iff_exists_fintype.mp hmem
  choose N hN using hz
  let P : Option I → ℝ := fun i => Option.elim i (1/6) (fun j => p j * (5/6))
  let B : Option I → J.Edge → Bool := fun i e =>
    Option.elim i (decide (¬ M e)) (fun j => decide (¬ (N j).val e))
  refine ⟨Option I,inferInstance,P,B,none,?_,?_,?_,?_,rfl,by simp [B]⟩
  · rintro (_|i)
    · norm_num [P]
    · exact mul_nonneg (hp i) (by norm_num)
  · rw [Fintype.sum_option]
    change 1/6 + (∑ i, p i * (5/6)) = 1
    rw [← sum_mul,hs]; norm_num
  · rintro (_|i)
    · simpa [B] using hM
    · simpa [B] using (N i).property
  intro e
  have he := congrFun heq e
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,← hN,v,x] at he
  have hsum : (∑ i, if B i e then P i else 0) * 6 +
      (∑ i, p i * ((if M e then 1 else 0) + (if (N i).val e then 5 else 0))) =
      6 * ∑ i, p i := by
    rw [Fintype.sum_option,add_mul]
    set a := (if B none e then P none else 0) * 6
    rw [show a = ∑ i, p i * a by rw [← sum_mul,hs,one_mul],
      sum_mul,← sum_add_distrib,← sum_add_distrib,mul_sum]
    apply sum_congr rfl
    intro i _
    by_cases hm : M e <;> by_cases hn : (N i).val e <;>
      simp [a,P,B,hm,hn] <;> ring
  rw [he,hs] at hsum
  linarith

end
end Gap.Adaptive
