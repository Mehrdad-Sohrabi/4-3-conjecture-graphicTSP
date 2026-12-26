import Gap.Adjacent

/-! # Shortening a doubled arm, Section 9.3

An arm is indexed by vertices 0 through k. Only this initial segment
of the sequence matters. Deleting a copy of each of its edges preserves
the support, including when other labelled edges have the same endpoints.
-/
noncomputable section
namespace Gap.Arm
open Finset Adjacent Replacement
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {m : V → V → ℕ} {s t : V} {r : ℕ → V} {k : ℕ}

def Simple (r : ℕ → V) (k : ℕ) : Prop :=
  ∀ i j, i ≤ k → j ≤ k → i < j → r i ≠ r j

theorem strip (hs : Simple r k) (hm : ∀ i j, m i j = m j i)
    (hd : ∀ i, i < k → 2 ≤ m (r i) (r (i+1))) :
    ∃ n, (∀ i j, n i j = n j i) ∧ (∀ i j, n i j = 0 ↔ m i j = 0) ∧
      length n + k = length m ∧
      ∀ i, (deg n i + (if i = r 0 then 1 else 0) + (if i = r k then 1 else 0)) % 2 =
        deg m i % 2 := by
  induction k generalizing m with
  | zero =>
    refine ⟨m,hm,fun _ _ => Iff.rfl,by simp,fun i => ?_⟩
    split <;> omega
  | succ k ih =>
    obtain ⟨y,hy⟩ := withdraw hm (hs k (k+1) (by omega) le_rfl (by omega)) 1
      ((by decide : 1 ≤ 2).trans (hd k (by omega)))
    have hsym : ∀ i j, y i j = y j i := (sym_iff _ _ _ _).mp (hy ▸ hm)
    have h₂ := hd k (by omega)
    rw [hy] at h₂
    have hne := hs k (k+1) (by omega) le_rfl (by omega)
    have hk : 0 < y (r k) (r (k+1)) := by
      simp [link,hne.symm] at h₂
      omega
    have hk' : 0 < y (r (k+1)) (r k) := hsym _ _ ▸ hk
    have hd' (i) (hi : i < k) : 2 ≤ y (r i) (r (i+1)) := by
      have ht := hd i (by omega)
      rw [hy] at ht
      simpa [link,hs i (k+1) (by omega) le_rfl (by omega),
        hs (i+1) (k+1) (by omega) le_rfl (by omega)] using ht
    obtain ⟨n,hn,hz,hl,hp⟩ := ih (fun i j _ _ h => hs i j (by omega) (by omega) h)
      hsym hd'
    refine ⟨n,hn,?_,?_,?_⟩
    · intro i j
      rw [hz,hy]
      unfold link
      split_ifs <;> grind
    · rw [hy,link_length,Nat.cast_succ]
      norm_num
      linarith
    · intro i
      specialize hp i
      rw [hy,link_deg]
      omega

/-- Both the closed and open states can be shortened by the same operation. -/
theorem replace (hs : Simple r k) (ha : G.Adj (r 0) (r k))
    (hd : ∀ i, i < k → 2 ≤ m (r i) (r (i+1))) (bit : Bool)
    (hc : bit = false → Tour G m) (ho : bit = true → OpenTour G s t m) :
    ∃ n, (bit = false → Tour G n) ∧ (bit = true → OpenTour G s t n) ∧
      length n + k = length m + 1 := by
  have hm : (∀ i j, m i j = m j i) ∧ (∀ i j, ¬ G.Adj i j → m i j = 0) ∧
      (∀ S : Finset V, S.Nonempty → S ≠ univ → 0 < cut m S) := by
    cases h : bit
    · exact ⟨(hc h).symm,(hc h).supp,(hc h).conn⟩
    · exact ⟨(ho h).symm,(ho h).supp,(ho h).conn⟩
  obtain ⟨n,hn,hz,hl,hp⟩ := strip hs hm.1 hd
  let y := link n (r 0) (r k) 1
  have hy : ∀ i j, y i j = y j i := (sym_iff _ _ _ _).mpr hn
  have hsup : ∀ i j, ¬ G.Adj i j → y i j = 0 :=
    (supp_iff _ ha _).mpr fun i j h => (hz i j).mpr (hm.2.1 _ _ h)
  have hconn (S : Finset V) (hne : S.Nonempty) (hpr : S ≠ univ) : 0 < cut y S := by
    have he : 0 < cut n S := by
      by_contra! h
      have hf := Nat.eq_zero_of_le_zero h
      simp only [cut,sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)] at hf
      apply (hm.2.2 S hne hpr).ne'
      exact sum_eq_zero fun i hi => sum_eq_zero fun j hj => (hz i j).mp (hf i hi j hj)
    unfold y
    rw [cut_link]
    omega
  refine ⟨y,fun h => ⟨hy,hsup,?_,hconn⟩,fun h => ⟨hy,hsup,?_,hconn⟩,?_⟩
  · intro i
    rw [Nat.even_iff,show y = link n _ _ 1 from rfl,link_deg,hp]
    exact Nat.even_iff.mp ((hc h).even i)
  · intro i
    rw [Nat.odd_iff,show y = link n _ _ 1 from rfl,link_deg,hp,← Nat.odd_iff]
    exact (ho h).odd _
  · unfold y
    rw [link_length]
    norm_num
    linarith

end Gap.Arm
