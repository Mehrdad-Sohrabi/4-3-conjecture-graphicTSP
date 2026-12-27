import Poly.TrimSetup
import Poly.TrimCore
import Poly.TrimSwitch

/-! The vertices are processed exactly once. Switching at a vertex cannot
create a closed set and destroys every closed set containing that vertex. -/
namespace Poly.Trim
open Gap Gap.Slots Finset
variable {n : ℕ} {U F : SimpleGraph (Fin n)} {x : SetUp} {s : List ℕ}
    {p q : Fin n → Finset (Fin n)}

theorem one_cap {i j : Fin n} (h : F.Adj i j) : capacity F i = 1 := by
  have hm : (neigh F i).Nonempty := ⟨j,mem_neigh.mpr h⟩
  simp [capacity,hm]

theorem Good.bound (h : Good U F p) : Bound p := by
  intro i
  rw [h.1.card]
  exact (min_le_left _ _).trans (two_cap F i)

theorem Good.switch (h : Good U F p) {v a b : Fin n}
    (ha : a ∈ p v) (hb : b ∈ neigh U v) (hbn : b ∉ p v)
    (he : ∀ i, i ≠ v → q i = p i) (hv' : q v = {a,b})
    {T : Finset (Fin n)} (hT : Closed p T) (hv : v ∈ T) :
    Good U F q ∧ ∀ S, Closed q S → Closed p S ∧ v ∉ S := by
  have hsat := saturated h.1 (two_cap F) hT hv
  have hcard : (p v).card = 2 := by rw [← hsat,(hT _ hv).1]
  have haT : a ∈ T := (hT v hv).2 (hsat.symm ▸ ha)
  have hneab : a ≠ b := fun h => hbn (h ▸ ha)
  have hsafe : ¬ F.Adj a b := by
    intro had
    have hle := h.1.kept_le a
    rw [(hT a haT).1,one_cap had] at hle
    omega
  have hq : Full U (capacity F) q := by
    constructor
    · intro i
      by_cases hi : i = v
      · rw [hi,hv']
        exact insert_subset (h.1.subset v ha) (singleton_subset_iff.mpr hb)
      rw [he i hi]
      exact h.1.subset i
    · intro i
      by_cases hi : i = v
      · rw [hi,hv',card_pair hneab,← h.1.card]
        exact hcard.symm
      rw [he i hi]
      exact h.1.card i
  refine ⟨⟨hq,?_⟩,?_⟩
  · intro i
    by_cases hi : i = v
    · right
      rw [hi,hv']
      intro j hj k hk
      simp only [mem_insert,mem_singleton] at hj hk
      rcases hj with rfl|rfl <;> rcases hk with rfl|rfl <;> simp_all [F.adj_comm]
    rw [he i hi]
    exact h.2 i
  intro S hS
  have hvS := broken h.1 hq (two_cap F) he hv' haT hbn hT hv hS
  exact ⟨away h.1 (two_cap F) he hS hvS,hvS⟩

theorem choose_mark (hx : Ready U F x) (s : List ℕ) (i : Fin n) :
    marks n (choose x s) i = if i.val ∈ s then marks n x.1 i else marks n x.2.1 i := by
  simp only [marks,choose,hx.size,row_range,List.contains_iff_mem]
  split <;> rfl

theorem one (hx : Ready U F x) (hp : Good U F (marks n (choose x s)))
    (i : Fin n) (hi : i.val ∈ s) :
    Good U F (marks n (choose x (step x s i.val))) ∧
      ∀ S, Closed (marks n (choose x (step x s i.val))) S →
        Closed (marks n (choose x s)) S ∧ (i ∈ S → (neigh U i).card ≤ 2) := by
  have hn : (choose x s).length = n := by simp [choose,hx.size]
  unfold step
  split
  next h =>
    simp only [Bool.and_eq_true,List.contains_iff_mem,hx.large,
      core_spec hn hp.bound] at h
    obtain ⟨hgt,T,hT,hv⟩ := h
    have hsat := saturated hp.1 (two_cap F) hT hv
    have he := choose_mark hx s i
    rw [ite_eq_left hi] at he
    have hc : (marks n x.1 i).card = 2 := by rw [← he,← hsat,(hT i hv).1]
    obtain ⟨a,ha,b,hb,hbn,hchange⟩ := hx.change i hgt hc
    rw [← he] at ha hbn
    let q := marks n (choose x (s.filter fun j => j != i.val))
    have he' (j : Fin n) (hne : j ≠ i) : q j = marks n (choose x s) j := by
      simp [q,choose_mark hx,← Fin.ext_iff,hne]
    have hq : q i = {a,b} := by simp [q,choose_mark hx,hchange]
    obtain ⟨hg,haway⟩ := hp.switch ha hb hbn he' hq hT hv
    exact ⟨hg,fun S hS => ⟨(haway S hS).1,fun h => ((haway S hS).2 h).elim⟩⟩
  next h =>
    simp only [Bool.and_eq_true,List.contains_iff_mem,hx.large,
      core_spec hn hp.bound] at h
    exact ⟨hp,fun S hS => ⟨hS,fun hv => le_of_not_gt fun hgt => h ⟨hgt,S,hS,hv⟩⟩⟩

theorem pass (hx : Ready U F x) (xs : List ℕ) (hs : xs ⊆ s)
    (hv : Valid n xs) (hp : Good U F (marks n (choose x s))) :
    let q := marks n (choose x (xs.foldl (step x) s))
    Good U F q ∧ ∀ S, Closed q S → Closed (marks n (choose x s)) S ∧
      ∀ i ∈ S, i.val ∈ xs → (neigh U i).card ≤ 2 := by
  induction xs generalizing s with
  | nil => exact ⟨hp,fun _ h => ⟨h,by simp⟩⟩
  | cons k ks ih =>
    let i : Fin n := ⟨k,hv.2 k (.head _)⟩
    obtain ⟨hg,ha⟩ := one hx hp i (hs (.head _))
    have hs' : ks ⊆ step x s k := by
      intro j hj
      have hm := hs (.tail _ hj)
      have hne : j ≠ k := by
        rintro rfl
        exact (List.nodup_cons.mp hv.1).1 hj
      unfold step
      split <;> simp [hm,hne]
    obtain ⟨hg',hb⟩ := ih hs' (hv.sub (List.sublist_cons_of_sublist _ (List.Sublist.refl _))) hg
    refine ⟨hg',fun S hS => ⟨(ha S (hb S hS).1).1,?_⟩⟩
    intro j hj hmem
    rcases List.mem_cons.mp hmem with he|hmem
    · obtain rfl : j = i := Fin.ext he
      exact (ha S (hb S hS).1).2 hj
    exact (hb S hS).2 j hj hmem

end Poly.Trim
