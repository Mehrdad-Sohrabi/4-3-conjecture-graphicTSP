import Gap.JoinDualMobile

/-! # Identifying the two crossing labels of the quiet shore -/
noncomputable section
namespace Gap.Source.Dual
open Finset Sum Labelled Circle.Stem Slots Terminal Missing Gap.Source.Patch
open scoped Classical
variable {X V D E : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    [Fintype E] [Fintype D] {G H : SimpleGraph V} {p c a : V} {A B : E → V} {f : V → ℕ}
    {L : Exterior X V D} {d : D} {Z : Finset V}
    {j k : E} {x y : ↥Z}

variable {u v : V}

theorem unique_patch (h : Dual H c p a A B f)
    (hinj : ∀ i j, A i = A j → B i = B j → i = j) {i j : E}
    (hi : joins A B i u v) (hj : joins A B j u v) : i = j := by
  have := h.desc i
  have := h.desc j
  unfold joins at hi hj
  exact hinj i j (by grind) (by grind)

theorem allocated (h : Dual H c p a A B f) (hle : H ≤ G) (hc₀ : c ∈ Z) (hp : p ∉ Z) (hq : a ∉ Z) (hlk : L.Linked p a) (d : D)
    (hinj : ∀ i j, A i = A j → B i = B j → i = j)
    (hz : Shore.d G Z = 2) (hxy : x ≠ y)
    (hu : u ∉ Z) (hv : v ∉ Z) (hx : G.Adj u x.val) (hy : G.Adj v y.val)
    (hs : Strict (Blocks.part G Z) x y) (e : D) (ha : ∀ i ∈ Z, ¬L.Effective i) :
    Mobile L.a L.b L.z (Assessed L.a L.b (Quote G L p a d e)) := by
  have hc := Adaptive.all_edges hz hxy hu hv hx hy
  have ht (i) (hi : i ∈ crossing A B Z) :
      joins A B i u x.val ∨ joins A B i v y.val := by
    have hh := (mem_filter.mp hi).2
    unfold joins
    by_cases ho : A i ∈ Z
    · have := hc _ (hh.mp ho) _ ho (hle (h.host i)).symm
      tauto
    have := hc _ ho _ (by_contra fun hn => ho (hh.mpr hn)) (hle (h.host i))
    tauto
  obtain ⟨i,hi,hmin⟩ := exists_min_image Z f ⟨_,x.property⟩
  obtain ⟨j,rfl⟩ := h.down i ⟨ne_of_mem_of_not_mem hi hp,ne_of_mem_of_not_mem hi hq⟩
  have hb : B j ∉ Z := fun he => (h.desc _).not_ge (hmin _ he)
  obtain ⟨k,hkj,hk⟩ := h.second Z (by simp [hp,hq]) j hi hb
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
    · exact (hkj (unique_patch h hinj hk₀ hj₀)).elim
    · exact (ht _ hg).imp (fun hh => unique_patch h hinj hh hj₀) (fun hh => unique_patch h hinj hh hk₀)
    · exact (ht _ hg).symm.imp (fun hh => unique_patch h hinj hh hj₀) (fun hh => unique_patch h hinj hh hk₀)
    exact (hkj (unique_patch h hinj hk₀ hj₀)).elim
  have hh := heq (ht _ hj) (ht _ hk')
  rcases ht _ hj with h₁|h₁
  · have h₂ := (ht _ hk').resolve_left (fun ht => hkj (unique_patch h hinj ht h₁))
    exact @patch_mobile X V D E _ _ _ _ _ _ G H p c a A B f L Z j k _ _ h hle hc₀ hp hq hlk d hi hb hmin hh hkj.symm (hl hu h₁) (hl hv h₂) hxy hs e ha
  have h₂ := (ht _ hk').resolve_right (fun ht => hkj (unique_patch h hinj ht h₁))
  exact @patch_mobile X V D E _ _ _ _ _ _ G H p c a A B f L Z j k _ _ h hle hc₀ hp hq hlk d hi hb hmin hh hkj.symm (hl hv h₁) (hl hu h₂) hxy.symm (Adaptive.Marked.switch hs) e ha

end Gap.Source.Dual
