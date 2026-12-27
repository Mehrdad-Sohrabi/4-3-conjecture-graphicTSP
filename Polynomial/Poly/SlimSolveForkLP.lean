import Poly.SlimSolveForkBridge

/-! # Pricing the deletion or the split from LP cuts -/
namespace Poly.Slim.Fork
open GraphicTSP GraphicTSP.MGraph Poly.Cut Finset Poly.Slim.Near
variable {n : ℕ} {G : SimpleGraph (Fin n)} {v : Fin n}
  {x : Fin n → Fin n → ℝ}

theorem intact (h : Gap.TwoConnected G) (v : Fin n) : Intact (ofSimpleGraph G) v.val := by
  intro A hd
  let F := (Support.restrict n A).erase v
  have hno (i j : Fin n) (hi : i.val ∈ A) (hiv : i.val ≠ v.val)
      (hj : j.val ∉ A) (hjv : j.val ≠ v.val) : False := by
    obtain ⟨a,ha,b,hb,hbv,he⟩ := h v F (notMem_erase _ _)
      ⟨i,mem_erase.mpr ⟨fun hh => hiv (congrArg Fin.val hh),(Support.restrict_mem _ i).mpr hi⟩⟩
      ⟨j,fun h => hj ((Support.restrict_mem _ _).mp (mem_erase.mp h).2),
        fun h => hjv (congrArg Fin.val h)⟩
    obtain ⟨hav,ha'⟩ := mem_erase.mp ha
    have ha'' := (Support.restrict_mem _ _).mp ha'
    have hb' : b.val ∉ A := fun hx => hb (mem_erase.mpr ⟨hbv,(Support.restrict_mem _ _).mpr hx⟩)
    obtain ⟨e,he⟩ := (labels G).full a b he
    have he' : (leftEnd G e = a ∧ rightEnd G e = b) ∨
        (leftEnd G e = b ∧ rightEnd G e = a) := he
    have hz := hd e
    change ¬ ((leftEnd G e).val = v.val ∨ (rightEnd G e).val = v.val) →
      e ∉ delta (ofSimpleGraph G) A at hz
    simp only [boundary] at hz
    change ¬ ((leftEnd G e).val = v.val ∨ (rightEnd G e).val = v.val) →
      ¬ ¬ ((leftEnd G e).val ∈ A ↔ (rightEnd G e).val ∈ A) at hz
    simp only [Fin.val_inj] at hz
    grind
  intro i hi hiv j hj hjv
  let u : Fin n := ⟨i,List.mem_range.mp hi⟩
  let w : Fin n := ⟨j,List.mem_range.mp hj⟩
  exact ⟨fun h => by_contra (fun h' => hno u w h hiv h' hjv),
    fun h => by_contra (fun h' => hno w u h hjv h' hiv)⟩

noncomputable def val (x : Fin n → Fin n → ℝ) (e : (ofSimpleGraph G).Edge) := x (leftEnd G e) (rightEnd G e)

theorem cut_lb (hx : Gap.Feasible G x) {A : Finset ℕ} (ha : Proper (ofSimpleGraph G) A) :
    2 ≤ ∑ e ∈ delta (ofSimpleGraph G) A, val (G:=G) x e := by
  have hy := Support.proper (H:=ofSimpleGraph G) (n:=n) rfl ha
  have hh := hx.cuts _ hy.1 hy.2
  rw [← (labels G).cross hx] at hh
  refine hh.trans_eq ?_
  rw [delta,sum_filter]
  apply sum_congr rfl
  intro i _
  simp only [Support.restrict_mem]
  change (if ((ofSimpleGraph G).ends i).1 ∈ A ↔ ((ofSimpleGraph G).ends i).2 ∈ A
    then 0 else val (G:=G) x i) = _
  simp [ite_not]

theorem remove_light (hx : Gap.Feasible G x) (hp : Gap.Capped x)
    (i : (ofSimpleGraph G).Edge) (hi : val (G:=G) x i < 1) :
    Strong (omitEdge i) 2 := by
  intro A ha
  have ht := cut_lb hx (A:=A) ha
  have he := sum_le_sum (s:=delta (ofSimpleGraph G) A) (f:=val (G:=G) x)
    (g:=fun _ => (1:ℝ)) (fun e _ => hp _ _)
  simp only [sum_const,nsmul_eq_mul,mul_one] at he
  have hn : 2 ≤ (delta (ofSimpleGraph G) A).card := by exact_mod_cast ht.trans he
  by_cases h : i ∈ delta (ofSimpleGraph G) A
  · have hs := sum_lt_sum (s:=delta (ofSimpleGraph G) A) (f:=val (G:=G) x)
      (g:=fun _ => (1:ℝ)) (fun e _ => hp _ _) ⟨i,h,hi⟩
    simp only [sum_const,nsmul_eq_mul,mul_one] at hs
    have hh : 2 < (delta (ofSimpleGraph G) A).card := by exact_mod_cast ht.trans_lt hs
    rw [omit_account i,fee] at hh
    split at hh <;> omega
  have he' := not_not.mp (mt (boundary _).mpr h)
  rwa [omit_account i,fee,ite_eq_left he',zero_add] at hn

theorem light_or_high (hx : Gap.Feasible G x) (hp : Gap.Capped x) (hn : 4 ≤ n)
    (h4 : (ofSimpleGraph G).deg v.val = 4) :
    (∃ i, (ofSimpleGraph G).Incident i v.val ∧ Strong (omitEdge i) 2) ∨
      (n : ℝ) + 1 ≤ Gap.cost x := by
  by_cases hex : ∃ i, (ofSimpleGraph G).Incident i v.val ∧ val (G:=G) x i < 1
  · obtain ⟨i,hi,he⟩ := hex
    exact .inl ⟨i,hi,remove_light hx hp i he⟩
  right
  have hv : Gap.deg x v = 4 := by
    rw [← (labels G).real_degree hx.symm hx.supp]
    have he : (4 : ℝ) = ((ofSimpleGraph G).deg v.val : ℝ) := by rw [h4];norm_num
    rw [he,deg,card_filter,Nat.cast_sum]
    apply sum_congr rfl
    intro i _
    have ht : (labels G).a i = v ∨ (labels G).b i = v ↔ (ofSimpleGraph G).Incident i v.val := by
      rw [Fin.ext_iff,Fin.ext_iff];rfl
    simp only [ht]
    by_cases hi : (ofSimpleGraph G).Incident i v.val
    · rw [ite_eq_left hi,ite_eq_left hi,Nat.cast_one]
      exact le_antisymm (hp _ _) (le_of_not_gt fun h => hex ⟨i,hi,h⟩)
    simp [hi]
  have hs : (∑ _i ∈ univ.erase v, (2:ℝ)) ≤ ∑ i ∈ univ.erase v, Gap.deg x i :=
    sum_le_sum fun i _ => hx.two_le_deg (by simp;omega) i
  have he : (((univ.erase v).card : ℝ) + 1) = n := by
    exact_mod_cast (card_erase_add_one (mem_univ v)).trans (card_univ.trans (Fintype.card_fin n))
  rw [Gap.cost,← add_sum_erase _ _ (mem_univ v),hv]
  rw [sum_const,nsmul_eq_mul] at hs
  linarith

theorem strong_host (hx : Gap.Feasible G x) (hp : Gap.Capped x) :
    Strong (ofSimpleGraph G) 2 := by
  intro A ha
  have h := (cut_lb hx ha).trans (sum_le_sum (g:=fun _ => (1:ℝ)) (fun _ _ => hp _ _))
  simp only [sum_const,nsmul_eq_mul,mul_one] at h
  exact_mod_cast h

end Poly.Slim.Fork
