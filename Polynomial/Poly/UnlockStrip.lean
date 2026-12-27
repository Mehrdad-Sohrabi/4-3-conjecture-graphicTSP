import Poly.UnlockReopen

/-! # A deterministic one-copy withdrawal along a doubled arm -/
namespace Poly.Unlock
open Gap Gap.Adjacent Gap.Replacement Finset Poly.Trim Poly.Block
open scoped Classical
variable {N k : ℕ} {G : SimpleGraph (Fin N)} {m : Fin N → Fin N → ℕ} {r : ℕ → Fin N}
    {p x : Fin N}

def trail (r : ℕ → Fin N) : ℕ → PrismCost.Edges
  | 0 => []
  | k+1 => ((r k).val,(r (k+1)).val) :: trail r k

lemma trail_zero : trail r 0 = [] := rfl
lemma trail_next : trail r (k+1) = ((r k).val,(r (k+1)).val) :: trail r k := rfl

def minus (m : Fin N → Fin N → ℕ) (l : PrismCost.Edges) := fun i j => m i j - read N l i j

lemma minus_nil : minus m [] = m := by funext i j; simp [minus,read,draw,tourMatrix,matrixEntry]

lemma minus_link (l : PrismCost.Edges) :
    minus (link m p x 1) ((p.val,x.val)::l) = minus m l := by
  funext i j
  rw [minus,read_cons,minus,link,link]
  omega

theorem withdrawArm (hs : Gap.Arm.Simple r k) (hm : ∀ i j, m i j = m j i)
    (hd : ∀ i, i < k → 2 ≤ m (r i) (r (i+1))) :
    let n := minus m (trail r k); (∀ i j, n i j = n j i) ∧ (∀ i j, n i j = 0 ↔ m i j = 0) ∧
      length n + k = length m ∧
      ∀ i, (deg n i + (if i = r 0 then 1 else 0) + (if i = r k then 1 else 0)) % 2 =
        deg m i % 2 := by
  dsimp only
  induction k generalizing m with
  | zero =>
    rw [trail_zero, minus_nil]
    refine ⟨hm,fun _ _ => Iff.rfl,by simp,fun i => ?_⟩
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
    obtain ⟨hn,hz,hl,hp⟩ := ih (fun i j _ _ h => hs i j (by omega) (by omega) h)
      hsym hd'
    rw [hy,trail_next,minus_link,← hy]
    refine ⟨hn,?_,?_,?_⟩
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


lemma withdrawArm_spec (hs : Gap.Arm.Simple r k) (ht : OpenTour G (r 0) (r k) m)
    (hd : ∀ i, i < k → 2 ≤ m (r i) (r (i+1))) (hk : 0 < k) :
    Tour G (minus m (trail r k)) ∧
      Gap.length (minus m (trail r k)) + k = Gap.length m := by
  obtain ⟨hn,hz,hl,hp⟩ := withdrawArm hs ht.symm hd
  refine ⟨⟨hn,fun i j h => (hz i j).mpr (ht.supp _ _ h),?_,?_⟩,hl⟩
  · intro i
    have := hs 0 k (by omega) le_rfl hk
    have hh := ht.odd i
    rw [Nat.odd_iff] at hh
    rw [Nat.even_iff]
    specialize hp i
    split_ifs at hp <;> grind
  intro S hne hpr
  by_contra! h
  have hf := Nat.eq_zero_of_le_zero h
  simp only [cut,sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)] at hf
  apply (ht.conn S hne hpr).ne'
  exact sum_eq_zero fun i hi => sum_eq_zero fun j hj => (hz i j).mp (hf i hi j hj)

lemma double_open (h : OpenTour G p x m) {i j : Fin N} (he : G.Adj i j) :
    OpenTour G p x (link m i j 2) := by
  refine ⟨(sym_iff _ _ _ _).mpr h.symm,(supp_iff _ he _).mpr h.supp,?_,?_⟩
  · intro v
    rw [Nat.odd_iff,link_deg,← h.odd,Nat.odd_iff]
    split_ifs <;> omega
  intro S hne hpr
  have := h.conn S hne hpr
  rw [cut_link]
  omega

end Poly.Unlock
