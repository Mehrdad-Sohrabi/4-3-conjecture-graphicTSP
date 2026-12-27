import Poly.MatchAttempts
import Poly.MatchPickSpec

/-! # Exact simulation of resets -/
namespace Poly.Matching.Batch
open Finset GraphicTSP GraphicTSP.Search Graph
variable {G : MGraph} (hG : G.WF) (hd : 1 ≤ G.edges.length) (x : Point G.Edge) (D : ℕ)
  (R : List (Finset G.Edge)) (M C : Finset G.Edge)

theorem candidates_iff (q : ℚ) :
    q ∈ candidates (values x) (mask G M) ↔ q = x.mass ∨ ∃ e ∈ M, x.r e = q := by
  rw [candidates,List.mem_cons,values_size,List.mem_map]
  refine or_congr Iff.rfl ⟨?_,?_⟩
  · rintro ⟨i,hi,he⟩
    obtain ⟨hi,h⟩ := List.mem_filter.mp hi
    let e : G.Edge := ⟨i,List.mem_range.mp hi⟩
    refine ⟨e,?_,?_⟩
    · change (mask G M).getD e.val false = true at h
      rwa [contains,decide_eq_true_eq] at h
    exact (values_at x e).symm.trans he
  rintro ⟨e,he,rfl⟩
  exact ⟨e.val,List.mem_filter.mpr
    ⟨List.mem_range.mpr e.isLt,by rw [contains,decide_eq_true_eq];exact he⟩,values_at _ _⟩

theorem maxCap_eq : maxCap (values x) (mask G M) = cap x M := by
  obtain ⟨q,hq⟩ := exists_argminBy (key:=id) (l:=candidates (values x) (mask G M))
    (by simp [candidates])
  rw [maxCap,hq,Option.getD_some]
  refine le_antisymm (argminBy_le hq ((candidates_iff x M _).mpr (cap_mem _ _))) ?_
  rcases (candidates_iff x M _).mp (argminBy_mem hq) with rfl|⟨e,he,rfl⟩
  · exact cap_mass _ _
  exact cap_edge _ he

theorem slope_eq : slope (mask G M) (mask G C) = hits M C - 1 := by
  have h (m : Mask) : m.count true = (m.map fun b => if b then 1 else 0).sum := by
    induction m with
    | nil => rfl
    | cons b l ih => cases b <;> simp [ih,Nat.add_comm]
  have hm : (mask G M).length = G.edges.length := List.length_ofFn
  rw [slope,hm,tabulate,h,List.map_ofFn,List.sum_ofFn]
  congr 1
  simp only [Function.comp_apply,contains,Bool.and_eq_true,decide_eq_true_eq]
  rw [← sum_filter]
  simp [hits,← mem_inter]

theorem excess_eq : excess (values x) (mask G C) = slack x C := by
  rw [excess,values_size,tabulate,List.sum_ofFn]
  simp only [contains,values_at,decide_eq_true_eq]
  rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  rfl

def ratio (a : Amount) : Ratio := (a.t,a.q)

theorem reduction (p : Request) (hp : p = (stage hG hd x D,mask G M)) :
    amount p (true,mask G C) = ratio (reduce x M C) := by
  rw [hp]
  change (excess (values x) (mask G C) / slope (mask G M) (mask G C),
    slope (mask G M) (mask G C)) = _
  rw [excess_eq,slope_eq]
  rfl

theorem retry_iter (n : ℕ) (a : Amount) (s : Flag)
    (ha : amount (stage hG hd x D,mask G M) s = ratio a) :
    amount (stage hG hd x D,mask G M) ((retry (stage hG hd x D,mask G M))^[n] s) =
      ratio (reset (engine hG hd) x M a n).out := by
  induction n generalizing s a with
  | zero => exact ha
  | succ n ih =>
    rw [Function.iterate_succ_apply,reset]
    cases h : (engine hG hd).sep (x.sub M a.t) with
    | none =>
      have he : retry (stage hG hd x D,mask G M) s = s := by
        simp only [retry,ha,ratio,probe_eq,h]
        rfl
      rw [he,Function.iterate_fixed he n]
      exact ha
    | some C =>
      have he : retry (stage hG hd x D,mask G M) s = (true,mask G C) := by
        simp only [retry,ha,ratio,probe_eq,h]
        rfl
      rw [he]
      exact ih _ _ (reduction hG hd x D M C _ rfl)

theorem resolve_eq :
    resolve (stage hG hd x D,mask G M) =
    ratio (reset (engine hG hd) x M ⟨cap x M,1⟩ (Fintype.card G.Edge)).out := by
  simp only [resolve,stage_size,Fintype.card_fin]
  exact retry_iter hG hd x D M _ _ _ (congrArg (fun q => (q,1)) (maxCap_eq x M))

end Poly.Matching.Batch
