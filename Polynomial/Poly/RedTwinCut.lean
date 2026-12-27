import Poly.RedTwinOrder
import Gap.SourcePatchOrder

/-! # A bipolar order crosses every two-edge interior shore once in either direction -/
namespace Poly.Unlock.RedTwin
open Finset Gap Gap.Source.Patch Gap.Links Gap.Labelled Gap.Terminal
open scoped Classical
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : SimpleGraph V} {L : Ends V E} {s t : V} {f : V → ℕ}
    {A B : E → V} {R : E → Bool} {Z : Finset V} {u v : V} {x y : ↥Z} {j k : E}

structure Gate (A B : E → V) (Z : Finset V) (x y : ↥Z) (j k : E) : Prop where
  out : A j ∈ Z
  away : B j ∉ Z
  enter : A k ∉ Z
  ne : j ≠ k
  cut : crossing A B Z = {j,k}
  tips : (tip A B Z j x.val ∧ tip A B Z k y.val) ∨
    (tip A B Z j y.val ∧ tip A B Z k x.val)
  distinct : x ≠ y

omit [Fintype V] in
lemma Rotor.only (h : Rotor G L s t f A B R) {i j : E}
    (hi : joins A B i u v) (hj : joins A B j u v) : i = j := by
  have := h.descend i
  have := h.descend j
  unfold joins at hi hj
  exact h.unique i j (by grind) (by grind)

theorem Rotor.gate (h : Rotor G L s t f A B R) (hs : s ∉ Z) (ht : t ∉ Z)
    (hz : Shore.d G Z = 2) (hxy : x ≠ y)
    (hu : u ∉ Z) (hv : v ∉ Z) (hx : G.Adj u x.val) (hy : G.Adj v y.val) :
    ∃ j k, Gate A B Z x y j k := by
  have hc := Adaptive.all_edges hz hxy hu hv hx hy
  have ht' (i) (hi : i ∈ crossing A B Z) :
      joins A B i u x.val ∨ joins A B i v y.val := by
    have hh := (mem_filter.mp hi).2
    unfold joins
    by_cases ho : A i ∈ Z
    · have := hc _ (hh.mp ho) _ ho (h.adj i).symm
      tauto
    have := hc _ ho _ (by_contra fun hn => ho (hh.mpr hn)) (h.adj i)
    tauto
  obtain ⟨i,hi,hmin⟩ := exists_min_image Z f ⟨_,x.property⟩
  obtain ⟨j,rfl⟩ := h.down i (ne_of_mem_of_not_mem hi ht)
  have hb : B j ∉ Z := fun he => (h.descend _).not_ge (hmin _ he)
  obtain ⟨l,hl,hmax⟩ := exists_max_image Z f ⟨_,x.property⟩
  obtain ⟨k,rfl⟩ := h.up l (ne_of_mem_of_not_mem hl hs)
  have ha : A k ∉ Z := fun he => (h.descend _).not_ge (hmax _ he)
  have hkj : k ≠ j := fun hh => ha (hh.symm ▸ hi)
  have hk : A k ∈ Z ↔ B k ∉ Z := by simp [ha,hl]
  have hj : j ∈ crossing A B Z := mem_filter.mpr ⟨mem_univ _,by simp [hi,hb]⟩
  have hk' : k ∈ crossing A B Z := mem_filter.mpr ⟨mem_univ _,hk⟩
  have hl {w t : V} {g : E} (ho : w ∉ Z) (hj' : joins A B g w t) : tip A B Z g t :=
    hj'.elim (fun hh => .inr ⟨hh.2,hh.1.symm ▸ ho⟩) (fun hh => .inl ⟨hh.2,hh.1.symm ▸ ho⟩)

  have heq (hj₀ : joins A B j u x.val ∨ joins A B j v y.val)
      (hk₀ : joins A B k u x.val ∨ joins A B k v y.val) :
      crossing A B Z = {j,k} := by
    apply Subset.antisymm _ (insert_subset hj (singleton_subset_iff.mpr hk'))
    intro g hg
    rw [mem_insert,mem_singleton]
    rcases hj₀ with hj₀|hj₀ <;> rcases hk₀ with hk₀|hk₀
    · exact (hkj (h.only hk₀ hj₀)).elim
    · exact (ht' _ hg).imp (fun hh => h.only hh hj₀) (fun hh => h.only hh hk₀)
    · exact (ht' _ hg).symm.imp (fun hh => h.only hh hj₀) (fun hh => h.only hh hk₀)
    exact (hkj (h.only hk₀ hj₀)).elim
  have hh := heq (ht' _ hj) (ht' _ hk')
  refine ⟨j,k,hi,hb,ha,hkj.symm,hh,?_,hxy⟩
  rcases ht' _ hj with h₁|h₁
  · have h₂ := (ht' _ hk').resolve_left (fun ht => hkj (h.only ht h₁))
    exact .inl ⟨hl hu h₁,hl hv h₂⟩
  have h₂ := (ht' _ hk').resolve_right (fun ht => hkj (h.only ht h₁))
  exact .inr ⟨hl hv h₁,hl hu h₂⟩

lemma Gate.loads (h : Gate A B Z x y j k) (R C : E → Bool) (hl : ∀ e, A e ≠ B e)
    (he : ∀ i ∈ Z, Even (deg (matrix A B (copies R C)) i)) (i : ↥Z) :
    Odd (deg (matrix A B (Source.Patch.strip A B Z (copies R C))) i.val) ↔
      C j = true ∧ (i = x ∨ i = y) := by
  rcases h.tips with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact two_loads R C hl h.cut h.ne h₁ h₂ h.distinct he i
  rw [or_comm]
  exact two_loads R C hl h.cut h.ne h₁ h₂ h.distinct.symm he i

lemma Gate.unique (h : Gate A B Z x y j k) {e : E} (ha : A e ∈ Z) (hb : B e ∉ Z) :
    e = j := by
  have hm : e ∈ crossing A B Z := by simp [crossing,ha,hb]
  rw [h.cut,mem_insert,mem_singleton] at hm
  exact hm.resolve_right fun he => h.enter (he ▸ ha)

end Poly.Unlock.RedTwin
