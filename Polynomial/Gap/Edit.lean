import Gap.Local

/-!
# Degree-preserving changes and support minimality

After alternation we may reroute part of a unit base through the split
vertex. Only triangles through that vertex require a new check.
-/

namespace Gap.Incidence

open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {x z d w : V → V → ℝ} {c a b s t i j k u v : V}

lemma Site.balance (h : Site x z c a b s t) (hd : Shift x z c d) :
    deg (interim z d) c = deg z c + (d c a + d c b + d c s + d c t) / 2 := by
  have he : deg d c = d c a + d c b + d c s + d c t := by
    rw [restrict_row hd.fixed, h.four, sum_insert (by simp [h.ab,h.as',h.at']),
      sum_insert (by simp [h.bs,h.bt]), sum_pair h.st]
    ring
  unfold deg at he ⊢
  simp only [interim,sum_add_distrib,← Finset.sum_div,he]

lemma Site.outside (h : Site x z c a b s t) (hz : HalfOptimal x z)
    (ha : i ≠ a) (hb : i ≠ b) (hs : i ≠ s) (ht : i ≠ t) : z c i = 0 := by
  have hf : ¬ Frac (z c i) := by rw [← mem_fracRow,h.four]; simp [ha,hb,hs,ht]
  rcases hz.entries c i with h0 | h1 | h2
  · exact h0
  · exact (hf (by norm_num [Frac,h1])).elim
  · exact (split_no_unit hz h.split i h2).elim

lemma Site.base (h : Site x z c a b s t) (hz : HalfOptimal x z) : z a b = 1 := by
  obtain ⟨j,he,_,_,_,_,_,hu⟩ := pair_at hz.toPenaltyOptimal h.first (show a ∈ ({a,b} : Finset V) by simp)
  have hb : b ∈ ({a,j} : Finset V) := he ▸ (show b ∈ ({a,b} : Finset V) by simp)
  have hb' : b = j := by simpa [h.ab.symm] using hb
  rwa [hb']

lemma reject (hz : HalfOptimal x z) (hd : Shift x z c d)
    (hsym : ∀ i j, w i j = w j i) (hb : ∀ i j, 0 ≤ w i j ∧ w i j ≤ 1)
    (hsupp : ∀ i j, z i j = 0 → w i j = 0) (hdeg : ∀ i, deg w i = deg z i)
    (hoff : ∀ i j, i ≠ c → j ≠ c → w i j ≤ interim z d i j)
    (hlocal : ∀ i j, i ≠ c → j ≠ c → i ≠ j → deg x i < 3 → deg x j < 3 → deg x c < 3 →
      w c i + w i j + w c j ≤ 2)
    (hkill : ∃ i, 0 < z c i ∧ w c i = 0) : False := by
  have hw : PenaltyFeasible x w := by
    refine ⟨fun i j => (hb i j).1, hsym, fun i j => (hb i j).2,
      fun i j h => hsupp i j (hz.support i j h), ?_, ?_⟩
    · intro i hi
      rw [hdeg]
      exact hz.high i hi
    · intro i j k ij ik jk li lj lk
      by_cases hi : i = c
      · subst i
        rw [hsym k c]
        exact hlocal j k ij.symm ik.symm jk lj lk li
      by_cases hj : j = c
      · subst j
        linarith only [hlocal k i jk.symm ij ik.symm lk li lj,hsym i c]
      by_cases hk : k = c
      · subst k
        linarith only [hlocal i j ik jk ij li lj lk,hsym j c]
      exact (add_le_add (add_le_add (hoff i j hi hj) (hoff j k hj hk))
        (hoff k i hk hi)).trans
        (hd.triangle hz ij ik jk li lj lk hi hj (.inl hk) (fun h => (hk h).elim))
  have hp : penalty w = penalty z := by simp [penalty,hdeg]
  have hc : cost w = cost z := by simp [cost,hdeg]
  obtain ⟨i,hi,hi'⟩ := hkill
  exact hi.ne' (hz.minimal w hw hp.le hc.le hsupp c i hi')

def bump (a b : V) (r : ℝ) (i j : V) : ℝ :=
  (if j = b then if i = a then r else 0 else 0) +
  (if j = a then if i = b then r else 0 else 0)

def patch (y : V → V → ℝ) (c u v : V) (r : ℝ) (i j : V) :=
  y i j + bump c u r i j + bump c v r i j - bump u v r i j

lemma patch_deg (y : V → V → ℝ) (c u v : V) (r : ℝ) (i : V) :
    deg (patch y c u v r) i = deg y i + (if i = c then 2 * r else 0) := by
  simp [deg,patch,bump,sum_add_distrib,sum_sub_distrib]
  split_ifs <;> ring

omit [Fintype V] in
lemma bump_symm (a b : V) (r : ℝ) (i j : V) : bump a b r i j = bump a b r j i := by
  unfold bump
  split_ifs <;> ring

omit [Fintype V] in
lemma patch_center (y : V → V → ℝ) {c u v : V} (hcu : c ≠ u) (hcv : c ≠ v) (r : ℝ) (j : V) :
    patch y c u v r c j = y c j + (if j = u then r else 0) + (if j = v then r else 0) := by
  simp [patch,bump,hcu,hcv]

omit [Fintype V] in
lemma patch_off (y : V → V → ℝ) {c u v i j : V} (huv : u ≠ v)
    (hi : i ≠ c) (hj : j ≠ c) (r : ℝ) :
    patch y c u v r i j =
      y i j - if (i = u ∧ j = v) ∨ (i = v ∧ j = u) then r else 0 := by
  simp [patch,bump,hi,hj]
  split_ifs <;> grind

lemma Site.reject_patch (h : Site x z c a b s t) (hz : HalfOptimal x z)
    (hd : Shift x z c d) {u v : V} {r : ℝ} (huv : u ≠ v)
    (hcu : Frac (z c u)) (hcv : Frac (z c v)) (hu : interim z d c u = 0)
    (hv : interim z d c v = 0) (huv' : z u v = 1) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hbal : d c a + d c b + d c s + d c t = -4 * r)
    (hlocal : ∀ i j, i ≠ c → j ≠ c → i ≠ j → deg x i < 3 → deg x j < 3 → deg x c < 3 →
      patch (interim z d) c u v r c i + patch (interim z d) c u v r i j +
        patch (interim z d) c u v r c j ≤ 2)
    (hkill : ∃ i, 0 < z c i ∧ patch (interim z d) c u v r c i = 0) : False := by
  let y := interim z d
  let w := patch y c u v r
  have hcu' : c ≠ u := fun h => by subst u; simp [hz.diagonal,Frac] at hcu
  have hcv' : c ≠ v := fun h => by subst v; simp [hz.diagonal,Frac] at hcv
  have hsym (i j : V) : w i j = w j i := by
    unfold w patch y
    rw [hd.sym hz i j,bump_symm c u r i j,bump_symm c v r i j,bump_symm u v r i j]
  have hrow (j : V) : 0 ≤ w c j ∧ w c j ≤ 1 ∧ (z c j = 0 → w c j = 0) := by
    unfold w y
    rw [patch_center _ hcu' hcv']
    by_cases hju : j = u
    · subst j
      simp [hu,huv,hr,hr',hcu.1.ne']
    by_cases hjv : j = v
    · subst j
      simp [hv,huv.symm,hr,hr',hcv.1.ne']
    simp only [hju,hjv,↓reduceIte,add_zero]
    exact ⟨(hd.bounds hz c j).1,(hd.bounds hz c j).2,fun h => hd.zero h⟩
  have hb (i j : V) : 0 ≤ w i j ∧ w i j ≤ 1 ∧ (z i j = 0 → w i j = 0) := by
    by_cases hi : i = c
    · subst i; exact hrow j
    by_cases hj : j = c
    · subst j; rw [hsym i c, hz.symm i c]; exact hrow i
    unfold w y
    rw [patch_off _ huv hi hj]
    split
    · rename_i hh
      have he : z i j = 1 := by
        rcases hh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact huv'
        · rw [hz.symm]; exact huv'
      rw [hd.unit he, he]
      exact ⟨by linarith,by linarith,by norm_num⟩
    · rw [sub_zero]
      exact ⟨(hd.bounds hz i j).1,(hd.bounds hz i j).2,fun h => hd.zero h⟩
  refine reject hz hd hsym (fun i j => ⟨(hb i j).1, (hb i j).2.1⟩)
    (fun i j => (hb i j).2.2) ?_ ?_ hlocal hkill
  · intro i
    unfold w y
    rw [patch_deg]
    by_cases hi : i = c
    · subst i
      rw [h.balance hd,hbal,ite_eq_left rfl]
      ring
    · simp [hi,hd.degree hz hi]
  · intro i j hi hj
    unfold w y
    rw [patch_off _ huv hi hj]
    split <;> linarith

end
end Gap.Incidence
