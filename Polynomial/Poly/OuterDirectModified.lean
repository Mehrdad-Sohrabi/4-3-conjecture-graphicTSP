import Poly.OuterDirect

/-! # Charging a row after a uniform deterministic change of its mask

The original law controls costs and vertex parity. Only the physical
matrix parity is compared to the modified row. This also permits the use
of saturation at any cubic site, because only positive-weight rows occur.
-/

namespace Poly.Outer.Direct
open Finset Gap Gap.Accounts Gap.Assembly Gap.Missing Gap.Labelled

variable {V F K I : Type} [Fintype V] [DecidableEq V] [Fintype F]
    [Fintype K] [DecidableEq K] [Fintype I]

def Modified (G : SimpleGraph V) (a b : F → V) (S R : Finset V) (rank : V → ℕ)
    (c : ℝ) (P : V → Finset F) (A : (F → Bool) → F → Bool) : Prop :=
  ∀ {I : Type} [Fintype I] (p : I → ℝ) (B : I → F → Bool),
    Law a b p B → (∀ i, 0 < p i) → Equipped P S p B → ∃ M : I → Piece V,
      (∀ i, Local G a b S R rank (B i) (M i)) ∧
      (∀ i, Reflects a b S (A (B i)) (M i)) ∧
      ∑ i, p i * (3 * length (M i)) ≤ c

variable {G : SimpleGraph V} {a b : F → V} {S R : Finset V} {rank : V → ℕ}
  {c : ℝ} {P Q : V → Finset F} {A D : (F → Bool) → F → Bool}

omit [Fintype V] in
theorem Reflects.transfer {C B : F → Bool} {m : Piece V} (h : Reflects a b S B m)
    (he : ∀ e, a e ∈ S → C e = B e) : Reflects a b S C m := by
  intro i j
  have hc : charged a b S C i j = charged a b S B i j := by
    unfold charged
    apply congrArg Finset.card
    ext e
    by_cases hh : a e ∈ S
    · simp [he e hh]
    simp [hh]
  rw [hc]
  exact h i j

theorem Modified.transfer (h : Modified G a b S R rank c P A)
    (he : ∀ C e, a e ∈ S → D C e = A C e) :
    Modified G a b S R rank c P D := by
  intro I inst p B hw hp hh
  obtain ⟨M,hm,hr,hs⟩ := h p B hw hp hh
  exact ⟨M,hm,fun i => (hr i).transfer (he (B i)),hs⟩

theorem Rule.modified (h : Rule G a b S R rank c P)
    (he : ∀ C e, a e ∈ S → A C e = C e) : Modified G a b S R rank c P A := by
  intro I inst p B hw _ hh
  obtain ⟨M,hm,hr,hs⟩ := h p B (hw.restrict _) hh
  exact ⟨M,hm,fun i => (hr i).transfer (he (B i)),hs⟩

theorem Modified.mono {d : ℝ} (h : Modified G a b S R rank c P A) (hle : c ≤ d) :
    Modified G a b S R rank d P A := by
  intro I inst p B hw hp he
  obtain ⟨M,hm,hr,hs⟩ := h p B hw hp he
  exact ⟨M,hm,hr,hs.trans hle⟩

theorem Modified.localize (h : Modified G a b S R rank c P A) (he : ∀ i ∈ S, Q i = P i) :
    Modified G a b S R rank c Q A := by
  intro I inst p B hw hp hh
  refine h p B hw hp ⟨?_,?_⟩
  · intro i v hv
    rw [← he v hv]
    exact hh.1 i v hv
  intro v hv
  rw [← he v hv]
  exact hh.2 v hv

variable {cell roots : K → Finset V} {owner : V → K} {base : V}
    {p : I → ℝ} {B : I → F → Bool} {price : K → ℝ}

theorem assemble (hc : ∀ v k, v ∈ cell k ↔ owner v = k)
    (hr : ∀ k, roots k ⊆ {base})
    (ho : ∀ k, ∀ v ∈ cell k, ∀ w ∈ cell k, rank v = rank w)
    (hl : Law a b p B) (hp : ∀ i, 0 < p i) (he : ∀ k, Equipped P (cell k) p B)
    (h : ∀ k, Modified G a b (cell k) (roots k) rank (price k) P A) :
    ∃ t : I → Piece V, (∀ i, Tour G (t i)) ∧ (∀ i, Reflects a b univ (A (B i)) (t i)) ∧
      (∑ i, p i * (3 * length (t i))) ≤ ∑ k, price k := by
  choose m hlocal hpar hcost using fun k => h k p B hl hp (he k)
  let M (i : I) (k : K) := m k i
  refine ⟨fun i => total (M i),fun i => Accounts.combine hc hr ho (hl.even i)
    (M i) (fun k => hlocal k i),fun i => total_reflects hc (fun k => hpar k i),?_⟩
  simp only [sum_length,mul_sum]
  rw [sum_comm]
  exact sum_le_sum (fun k _ => hcost k)

end Poly.Outer.Direct
