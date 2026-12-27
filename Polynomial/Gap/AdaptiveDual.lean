import Gap.AdaptiveCycles

/-! # Separating two labels by a perfect matching

This argument for the mixed odd/even case uses the same Edmonds dual.
If the matching constraint d implies b, every dual load for the shifted
costs is tight, and every nonzero potential is supported on a vertex
star. After subtracting the constant weight, vertex potentials must
therefore alternate on all edges other than b and d.
-/

namespace Gap.Adaptive
open Finset GraphicTSP GraphicTSP.Matching
open scoped Classical
noncomputable section
variable {J : MGraph}

def Potentials (J : MGraph) (w : J.Edge → ℚ) : Prop :=
  ∃ f : ℕ → ℚ, ∀ e, f (J.ends e).1 + f (J.ends e).2 = w e

private theorem one_dual (h : Primitive J) (S : List ℕ) (a : ℚ) (hs : IsOddSet J S)
    (ha : 3 ≤ S.length → 0 ≤ a) :
    3 * a ≤ (∑ e : J.Edge, if Crosses J S e then a else 0) ∧
    ((∑ e : J.Edge, if Crosses J S e then a else 0) ≤ 3 * a →
       Potentials J (fun e => if Crosses J S e then a else 0)) := by
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  by_cases he : ∃ v ∈ J.verts, ∀ e, Crosses J S e ↔ J.Incident e v
  · obtain ⟨v,hv,he⟩ := he
    have hc : (univ.filter (Crosses J S)).card = 3 := by
      rw [← h.cubic v hv,MGraph.deg]
      exact congrArg card (filter_congr fun i _ => he i)
    rw [hc,Nat.cast_ofNat]
    refine ⟨le_rfl,fun _ => ⟨fun i => if i = v then a else 0,?_⟩⟩
    intro e
    have hn := h.wf.fst_ne_snd e
    simp only [he,MGraph.Incident]
    split_ifs <;> grind
  have hlen : 3 ≤ S.length := by
    by_contra hlen
    obtain ⟨v,hv⟩ := eq_singleton_of_isOddSet hs hlen
    exact he ⟨v,hs.2.1 _ (by simp [hv]),by rw [hv]; exact crosses_singleton h.wf.fst_ne_snd v⟩
  have hk : (5 : ℚ) ≤ (univ.filter (Crosses J S)).card :=
    by exact_mod_cast (h.oddCut S hs).resolve_right he
  refine ⟨by nlinarith [ha hlen],?_⟩
  intro hl
  have hz : a = 0 := by nlinarith [ha hlen]
  exact ⟨fun _ => 0,by simp [hz]⟩

private theorem tight_dual (h : Primitive J) (π : Cert)
    (ha : ∀ p ∈ π, IsOddSet J p.1 ∧ (3 ≤ p.1.length → 0 ≤ p.2)) :
    3 * total π ≤ (∑ e, load J π e) ∧
    ((∑ e, load J π e) ≤ 3 * total π → Potentials J (load J π)) := by
  induction π with
  | nil => exact ⟨by simp [load,total],fun _ => ⟨fun _ => 0,by simp [load]⟩⟩
  | cons p π ih =>
    obtain ⟨hs,hp⟩ := ha p (by simp)
    obtain ⟨h₁,p₁⟩ := one_dual h _ _ hs hp
    obtain ⟨h₂,p₂⟩ := ih (fun u hu => ha u (by simp [hu]))
    have ht : total (p :: π) = p.2 + total π := by simp [total]
    have he (e) : load J (p :: π) e =
        (if Crosses J p.1 e then p.2 else 0) + load J π e := by simp [load]
    rw [ht,sum_congr rfl (fun e _ => he e),sum_add_distrib]
    refine ⟨by linarith,?_⟩
    intro hl
    obtain ⟨f,hf⟩ := p₁ (by linarith)
    obtain ⟨g,hg⟩ := p₂ (by linarith)
    refine ⟨fun v => f v + g v,?_⟩
    intro e
    rw [he]
    linarith [hf e,hg e]

def unit (b e : J.Edge) : ℚ := if e = b then 1 else 0

theorem tied (h : Primitive J) (b d : J.Edge)
    (ht : ∀ M, IsPerfectMatching J M → M d → M b) :
    Potentials J (fun e => unit b e - unit d e) := by
  let c := List.ofFn (fun e : J.Edge =>
    (if e = b then 1 else 0) + (if e = d then (0 : ℕ) else 1))
  have hc : c.length = J.edges.length := by simp [c]
  have he (e : J.Edge) : (c.getD e 0 : ℚ) = 1 + unit b e - unit d e := by
    rw [List.getD_eq_getElem c 0 (by rw [hc]; exact e.isLt)]
    simp only [c,List.getElem_ofFn,Fin.eta,unit]
    split_ifs <;> norm_num
  obtain ⟨M,hM,_⟩ := h.avoiding b
  obtain ⟨π,hπ⟩ := edmondsAlg_spec h.wf hc ⟨M,hM⟩
  let N := J.edgeSet (edmondsAlg (J,c))
  have hN : IsPerfectMatching J N := hπ.1
  have h₁ := sum_degIn_verts h.wf N
  have h₂ := sum_degIn_verts h.wf (fun _ => True)
  rw [sum_congr rfl (fun v hv => hN v (List.mem_toFinset.mp hv)),sum_const,
    smul_eq_mul,mul_one] at h₁
  rw [sum_congr rfl (fun v hv => (degIn_true v).trans
    (h.cubic v (List.mem_toFinset.mp hv))),sum_const,smul_eq_mul,filter_true,card_univ] at h₂
  have hn : (Fintype.card J.Edge : ℚ) = 3 * ((univ.filter N).card : ℚ) := by
    exact_mod_cast (show Fintype.card J.Edge = 3 * (univ.filter N).card by omega)
  have hsum : ∑ e : J.Edge, (c.getD e 0 : ℚ) = Fintype.card J.Edge := by
    simp only [he,sum_sub_distrib,sum_add_distrib,unit]
    simp
  have hl : (∑ e : J.Edge, (c.getD e 0 : ℚ)) ≤ 3 * total π := by
    rw [hsum,hn,← hπ.2.2,weight_cast]
    change _ ≤ 3 * (∑ e ∈ univ.filter N, (c.getD e 0 : ℚ))
    simp only [he,sum_sub_distrib,sum_add_distrib,unit,sum_const,nsmul_eq_mul,mul_one,
      sum_ite_eq',mem_filter,mem_univ,true_and]
    specialize ht N hN
    split_ifs <;> grind
  have hle := hπ.2.1.2
  have hs := sum_le_sum (s := univ) (fun e _ => hle e)
  obtain ⟨hp,hpot⟩ := tight_dual h π hπ.2.1.1
  obtain ⟨f,hf⟩ := hpot (hs.trans hl)
  have htight (e : J.Edge) : load J π e = c.getD e 0 := by
    by_contra hne
    exact (hl.trans hp).not_gt (sum_lt_sum (fun j _ => hle j)
      ⟨e,mem_univ _,lt_of_le_of_ne (hle e) hne⟩)
  refine ⟨fun i => f i - 1/2,fun e => ?_⟩
  linarith [hf e,htight e,he e]

end
end Gap.Adaptive
