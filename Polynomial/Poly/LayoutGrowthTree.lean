import Poly.LayoutGrowthOrder

/-! # Certified spanning trees that include every edge of the specified forest -/
namespace Poly.Layout.Growth
open Trim Gap Finset

variable {V : Type} [Fintype V] [DecidableEq V] {H F : SimpleGraph V}
    {p : Data} {I : V → ℕ} {r : V} {s : List ℕ} {A : Rows} {x y : V}

theorem earlier_sound (h : Read I p.2 A H) (hs : s ⊆ p.2) {j : ℕ}
    (hj : j ∈ earlier A s (I x)) : ∃ y, I y = j ∧ I y ∈ s ∧ H.Adj x y := by
  obtain ⟨hj,he⟩ := List.mem_filter.mp hj
  obtain ⟨y,rfl⟩ := (h.names _).mp (hs hj)
  exact ⟨y,rfl,hj,(h.adj _ _).mp (List.contains_iff_mem.mp he)⟩

namespace Fits
variable (h : Fits I H F r p)
include h

theorem first (hx : rank p (I x) = 0) : x = r := by
  have hh := (h.rank_props x).1
  rw [hx,past_zero] at hh
  exact h.host.inj ((beq_iff_eq.mp (List.mem_filter.mp hh).2).trans h.root.symm)

theorem added {k : ℕ} (hk : rank p (I x) = k+1) :
    I x ∉ past p k ∧ I x = (options p (past p k)).headD p.1.2.2 := by
  have hn : I x ∉ past p k := fun hx => by
    have := (h.rank_props x).2 k hx
    omega
  have hh := (h.rank_props x).1
  rw [hk] at hh
  exact ⟨hn,((past_step _ _).mp hh).2.resolve_left hn⟩

theorem distinct (he : rank p (I x) = rank p (I y)) : x = y := by
  cases hx : rank p (I x) with
  | zero => exact (h.first hx).trans (h.first (he.symm.trans hx)).symm
  | succ k =>
    exact h.host.inj ((h.added hx).2.trans (h.added (he.symm.trans hx)).2.symm)

theorem back (hx : x ≠ r) :
    ∃ y, I y = parent p (I x) ∧ H.Adj x y ∧ rank p (I y) < rank p (I x) ∧
    (∀ z, I z ∈ component p.1.2.1 p.2 (I x) → rank p (I z) < rank p (I x) → F.Adj x y) := by
  have hr : I x ≠ p.1.2.2 := fun h' => hx (h.host.inj (h'.trans h.root.symm))
  have hk : ∃ k, rank p (I x) = k+1 := by
    cases he : rank p (I x) with
    | zero => exact (hx (h.first he)).elim
    | succ k => exact ⟨_,rfl⟩
  obtain ⟨k,hk⟩ := hk
  obtain ⟨hn,he⟩ := h.added hk
  have hp : parent p (I x) =
      (earlier p.1.2.1 (past p k) (I x) ++ earlier p.1.1 (past p k) (I x)).headD (I x) := by
    simp [parent,hr,hk]
  by_cases hc : ∃ j ∈ candidates p (past p k) p.1.2.1, True
  · have hm : I x ∈ candidates p (past p k) p.1.2.1 := by
      rw [he]
      exact best_first hc
    obtain ⟨_,w,hw,hw'⟩ := (chosen_mem h.fixed (past_sub _ _)).mp hm
    have hu : parent p (I x) ∈ earlier p.1.2.1 (past p k) (I x) := by
      rw [hp]
      exact best_first ⟨I w,List.mem_filter.mpr ⟨hw,List.contains_iff_mem.mpr
        ((h.fixed.adj _ _).mpr hw')⟩,trivial⟩
    obtain ⟨y,hy,hm',ha⟩ := earlier_sound h.fixed (past_sub _ _) hu
    exact ⟨y,hy,h.sub ha,by rw [hk]; exact Nat.lt_succ_of_le ((h.rank_props y).2 _ hm'),
      fun _ _ _ => ha⟩
  have hn' : decode I (past p k) ≠ univ := fun h' => hn (in_decode.mp (h'.symm ▸ mem_univ x))
  have hm : I x ∈ options p (past p k) := by rw [he]; exact h.can_step k hn'
  obtain ⟨_,w,hw,hw'⟩ := (chosen_mem h.host (past_sub _ _)).mp
    ((List.mem_append.mp hm).resolve_left (fun hh => hc ⟨_,hh,trivial⟩))
  have hu : parent p (I x) ∈ earlier p.1.2.1 (past p k) (I x) ++ earlier p.1.1 (past p k) (I x) := by
    rw [hp]
    exact head_witness _ ⟨I w,List.mem_append.mpr (.inr (List.mem_filter.mpr
      ⟨hw,List.contains_iff_mem.mpr ((h.host.adj _ _).mpr hw')⟩))⟩
  have hy : ∃ y, I y = parent p (I x) ∧ I y ∈ past p k ∧ H.Adj x y := by
    rcases List.mem_append.mp hu with h'|h'
    · obtain ⟨v,hv,hm',ha⟩ := earlier_sound h.fixed (past_sub _ _) h'
      exact ⟨v,hv,hm',h.sub ha⟩
    exact earlier_sound h.host (past_sub _ _) h'
  obtain ⟨y,hy,hm',ha⟩ := hy
  refine ⟨y,hy,ha,by rw [hk]; exact Nat.lt_succ_of_le ((h.rank_props y).2 _ hm'),?_⟩
  intro z hz hz'
  have hh := h.fixed.propagate (List.Subset.refl _) (fun v => I v ∉ past p k) hn
    (fun i _ j _ hij hi hj => hc ⟨_,(chosen_mem h.fixed (past_sub p k)).mpr
      ⟨hi,j,hj,hij⟩,trivial⟩) hz
  exact (hh (monotone p (show rank p (I z) ≤ k by omega) (h.rank_props z).1)).elim

theorem tree :
    ∃ T : Links.Tree V, T.root = r ∧
    (∀ i, I (T.parent i) = parent p (I i)) ∧ (∀ i, T.depth i = rank p (I i)) ∧
    (∀ i, i ≠ r → H.Adj i (T.parent i)) ∧
    (∀ i j, F.Adj i j → T.parent i = j ∨ T.parent j = i) := by
  have ch (x : V) : ∃ y, I y = parent p (I x) ∧
      (x ≠ r → H.Adj x y ∧ rank p (I y) < rank p (I x) ∧
      (∀ z, I z ∈ component p.1.2.1 p.2 (I x) → rank p (I z) < rank p (I x) → F.Adj x y)) := by
    by_cases hx : x = r
    · exact ⟨r,by simp [parent,hx,h.root],fun hh => (hh hx).elim⟩
    obtain ⟨y,hy,ha⟩ := h.back hx
    exact ⟨_,hy,fun _ => ha⟩
  choose g hg ht using ch
  have fix : g r = r := h.host.inj (by rw [hg];simp [parent,h.root])
  let d (i : V) := rank p (I i)
  refine ⟨⟨g,r,d,fix,fun i hi => (ht i hi).2.1⟩,rfl,hg,fun _ => rfl,fun i hi => (ht i hi).1,?_⟩
  intro i j hij
  let S := decode I (component p.1.2.1 p.2 (I i))
  have hi : i ∈ S := in_decode.mpr (comp_self (h.host.named i))
  have cl : Forest.Closed F S := fun _ hh v he =>
    in_decode.mpr (h.fixed.component_step (h.fixed.named v) he (in_decode.mp hh))
  have hj := cl i hi j hij
  obtain ⟨z,hz,hmin⟩ := exists_min_image S d ⟨i,hi⟩
  have edge (x : V) (hx : x ∈ S) (hxz : x ≠ z) : x ≠ r ∧ F.Adj x (g x) := by
    have hlt : d z < d x :=
      lt_of_le_of_ne (hmin x hx) (fun he => hxz (h.distinct he.symm))
    have hn : x ≠ r := by
      intro hx'
      have := (h.rank_props r).2 0 (h.root_mem 0)
      unfold d at hlt
      rw [hx'] at hlt
      omega
    have hm := h.fixed.symmetric (List.Subset.refl _) (h.fixed.named i) (in_decode.mp hx)
    exact ⟨hn,(ht x hn).2.2 z (h.fixed.transitive (List.Subset.refl _) hm (in_decode.mp hz)) hlt⟩
  let q (x : V) := if x = z then z else g x
  have hh : Forest.Branch F S z q d := by
    refine ⟨hz,by simp [q],?_,?_,?_⟩
    · intro x hx hn
      exact (show q x = g x from if_neg hn).symm ▸ cl x hx _ (edge x hx hn).2
    · intro x hx hn
      rw [show q x = g x from if_neg hn]
      exact (ht x (edge x hx hn).1).2.1
    intro x hx hn
    rw [show q x = g x from if_neg hn]
    exact (edge x hx hn).2
  change g i = j ∨ g j = i
  rcases hh.exhausts h.forest hi hj hij with he|he
  · left
    by_cases hn : i = z
    · exact (hij.ne (by simpa [q,hn] using he)).elim
    simpa [q,hn] using he
  right
  by_cases hn : j = z
  · exact (hij.ne.symm (by simpa [q,hn] using he)).elim
  simpa [q,hn] using he

end Fits
end Poly.Layout.Growth
