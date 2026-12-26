import Gap.SourceShared

/-! Projection of the common exterior law. At a cubic vertex,
the even-degree rule and edge marginals already force saturation
on the positive support. -/
noncomputable section
namespace Gap.Accounts.Law
open Finset Labelled
open scoped Classical
variable {X D I : Type} [DecidableEq X] [Fintype D] [Fintype I]
    {a b : D → X} {w : I → ℝ} {C : I → D → Bool}

theorem saturated (h : Law a b w C) (i : I) (hi : 0 < w i) (x : X)
    (hx : (inc a b x).card = 3) :
    ((inc a b x).filter fun e => C i e).card = 2 := by
  let T (j : I) := (inc a b x).filter fun e => C j e
  have hb (j : I) (_ : j ∈ univ) : w j * (T j).card ≤ w j * (2:ℝ) := by
    apply mul_le_mul_of_nonneg_left _ (h.pos j)
    have hn : (T j).card ≤ 3 := (card_filter_le _ _).trans hx.le
    have he : Even (T j).card := h.even j x
    rw [Nat.even_iff] at he
    exact_mod_cast (show (T j).card ≤ 2 by omega)
  have hm : ∑ j, w j * (T j).card = ∑ j, w j * (2:ℝ) := by
    have hc (j) : w j * (T j).card = ∑ e ∈ inc a b x, if C j e then w j else 0 := by
      simp [← sum_filter,T,mul_comm]
    simp_rw [hc]
    rw [sum_comm,← sum_mul,h.prob]
    simp [h.marginal,hx]
    norm_num
  have h' := mul_left_cancel₀ hi.ne' ((sum_eq_sum_iff_of_le hb).mp hm i (mem_univ _))
  exact_mod_cast h'

end Gap.Accounts.Law

namespace Gap.Source
open Finset Slots Labelled Accounts Missing Circle.Stem
open scoped Classical
variable {X V D : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    [Fintype D] [DecidableEq D] {G : SimpleGraph V} {p q : V} {L : Exterior X V D}
    {P : X → Finset D} {d e : D}

omit [Fintype X] [DecidableEq D] in
theorem Realizable.positive (h : Realizable G L p q d e) :
    ∃ (r s : Bool) (I : Type) (_ : Fintype I) (w : I → ℝ) (C : I → D → Bool)
       (m : I → V → V → ℕ), (r = false → (neigh G p).card = 3) ∧
      (r = true ∨ s = true) ∧ (∀ i, 0 < w i) ∧ Law L.a L.b w C ∧
      (∀ i, Draw G L p q d e r s (C i) (m i)) ∧
      (∑ i, w i * (length (m i) + charge r (C i e) + charge s (C i d))) ≤
        4 * (Fintype.card V : ℝ) / 3 := by
  obtain ⟨r,s,I,f,w,C,m,hr,hs,hp,ht,hc,hd,hm⟩ := h.draw
  let J := univ.filter fun i => 0 < w i
  have hJ (i : ↥J) : 0 < w i.val := (mem_filter.mp i.property).2
  have hsum (g : I → ℝ) (hz : ∀ i, w i = 0 → g i = 0) :
      ∑ i : ↥J, g i.val = ∑ i, g i := by
    rw [← sum_subtype J (p:=fun i => i ∈ J) (fun _ => Iff.rfl)]
    exact sum_subset (subset_univ _) fun i _ h =>
      hz i (le_antisymm (not_lt.mp fun hh => h (mem_filter.mpr ⟨mem_univ _,hh⟩)) (hp i))
  refine ⟨r,s,↥J,inferInstance,fun i => w i.val,fun i => C i.val,fun i => m i.val,
    hr,hs,hJ,⟨fun i => (hJ i).le,(hsum w fun _ => id).trans ht,
      fun i => (hd i.val).external,?_⟩,fun i => hd i.val,?_⟩
  · intro j
    exact (hsum (fun i => if C i j then w i else 0) (by intros; simp_all only [ite_self])).trans (hc j)
  exact le_trans (hsum (fun i =>
    w i * (length (m i) + charge r (C i e) + charge s (C i d)))
    (by intro i hi; simp [hi])).le hm

namespace Requests
variable (h : Requests L P)

theorem shared (hreal : Realizable G (h.register p) p q (.inl d) (.inl e)) :
    ∃ (r s : Bool) (I : Type) (_ : Fintype I) (w : I → ℝ) (C : I → D → Bool)
       (m : I → V → V → ℕ), (r = false → (neigh G p).card = 3) ∧
      (r = true ∨ s = true) ∧ (∀ i, 0 < w i) ∧ Law L.a L.b w C ∧ Equipped P univ w C ∧
      (∀ i, Draw G L p q d e r s (C i) (m i)) ∧
      (∑ i, w i * (length (m i) + charge r (C i e) + charge s (C i d))) ≤
        4 * (Fintype.card V : ℝ) / 3 := by
  obtain ⟨r,s,I,f,w,C,m,hr,hs,hp,hl,hd,hm⟩ := hreal.positive
  have valid (i) : Missing.Valid P L.a L.b (C i) :=
    fun x => ⟨hl.even i x,hl.saturated i (hp i) x⟩
  let B (i) := C i ∘ Sum.inl
  have hw : Law L.a L.b w B := ⟨hl.pos,hl.prob,
    fun i => Missing.project P _ _ L.loopless (C i) (valid i),
    fun e => hl.marginal (.inl e)⟩
  refine ⟨r,s,I,f,w,B,m,hr,hs,hp,hw,⟨?_,?_⟩,?_,hm⟩
  · exact fun i x _ hx => selected_pair P _ _ h.legal (C i) (valid i) x
      (card_pos.mp (by rw [hx];decide)) hx
  · intro x _ hx
    apply Eq.trans _ (hl.marginal (.inr ⟨x,hx⟩))
    exact sum_congr rfl fun i _ => by rw [← flag_eq P _ _ h.legal _ (valid i) x hx];rfl
  intro i
  have hi := hd i
  exact ⟨hi.symm,hi.supp,hi.connected,fun v => by
      simpa only [h.load] using hi.parity v,
    hw.even i,fun x _ => hw.saturated i (hp i) x⟩

end Requests
end Gap.Source
