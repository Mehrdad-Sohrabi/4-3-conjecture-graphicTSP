import Gap.RingNarrow

/-! # Two-edge shores on a pruned tree or ear wiring, including a root -/
noncomputable section
namespace Gap.Ear.Wiring
open Finset Links Labelled Accounts Contraction Missing Circle.Stem Assembly
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {C : Cover G} {X : Wiring C.packing G} {k : C.Piece}
  {R : Finset V} {c : ℝ}

attribute [local instance 2500] SetLike.instFintype
variable (X : Wiring C.packing G) (k : C.Piece)


def QuietShore (Z : Finset V) :=
  (∀ v ∈ Z, C.Corner v → (X.insideAt k v).card = 2 → X.Active k v) ∧
  (∀ v ∈ Z, (X.insideAt k v).card = 3 → ¬X.Active k v)

def NarrowShore (t : V) (Z : Finset V) :=
  Z ⊆ fiber k ∧ t ∉ Z ∧ Branching X.a X.b (fiber k) Z ∧
    (crosses X.a X.b (fiber k) Z).card ≤ 2 ∧
    (∀ e, X.a e ∈ Z → X.b e ∈ fiber k) ∧ X.QuietShore k Z

def Limited (t : V) := (Missing.ports X.a X.b (fiber k) t).card ≤ 1 ∧
  ∀ v ∈ fiber k, v ≠ t → (X.insideAt k v).card + (Missing.ports X.a X.b (fiber k) v).card ≤ 3

theorem ring_shore (hr : C.RingMember k) (hex : ¬ C.Exceptional k) (hd : X.Down k)
    {t : V} (ht : t ∈ fiber k) (hs : X.Limited k t) {T : Finset V}
    (hn : X.NarrowShore k t T)
    (he : R = if Missing.ports X.a X.b (fiber k) t = ∅ then {t} else ∅) :
    GateCan G X.a X.b (fiber k) R X.level (base k - 4 * R.card) := by
  obtain ⟨hT,hl,hb,hc,ho,ha,hq⟩ := hn
  have h₁ : T ⊂ fiber k := ⟨hT,fun h => hl (h ht)⟩
  have hk : ¬Contraction.Plain k := by
    obtain ⟨v,hv,_⟩ := hb
    exact fun h => hl ((h v _ (mem_fiber.mp (hT hv)) (mem_fiber.mp ht)) ▸ hv)
  have hmem := X.member k C.subcubic (three k hk)
  have hst := sturdy_of_member hmem (three k hk)
  obtain ⟨Z,hz,hm⟩ := select_narrow hst h₁ hb hc
  have hn := fun e => (X.physical e).ne
  have hsmall := X.small k C.subcubic
  have hi := hm.inside hst hn hsmall
  obtain ⟨x,y,e,d,hc,hx,hy,hne,dx,dy,heq⟩ := hm.ends hst hn hsmall
  have hlev : ∀ v ∈ fiber k, ∀ w ∈ fiber k, X.level v = X.level w :=
    fun _ hv _ hw => X.level_eq k hv hw
  have hdeg (v : V) (hv : v ∈ Z) : (Missing.inner X.a X.b Z v).card ≤ 3 :=
    (card_le_card (inner_mono X.a X.b hm.sub.1 v)).trans (hsmall v (hm.sub.1 hv))
  refine shore_price X.physical hd hlev hmem hm.sub.1 hi ht (fun hh => hl (hz hh)) hc
    (fun f hf => ho f (hz hf)) (fun v hv => hs.2 v (mem_sdiff.mp hv).1) hs.1 he hdeg
    hx hy hne dx dy ?_ ?_
  · intro v hv hvx hvy hv'
    unfold Accounts.Active at hv'
    simp_rw [heq _ hv hvx hvy] at hv' ⊢
    have h₁ := hm.degree hst hn v hv
    rw [heq _ hv hvx hvy] at h₁
    have h₂ := hsmall v (hm.sub.1 hv)
    have h₃ : (X.insideAt k v).card ≠ 3 := fun h => hq v (hz hv) h hv'
    unfold insideAt at h₂ h₃
    omega
  · intro h
    apply X.narrow_strict k hm hr hex x y hne dx dy heq
    intro v hv hv' h₂
    have hs := ha v (hz hv) hv' h₂
    by_cases h₁ : v = x.val
    · subst v
      have h₃ := (mem_filter.mp (show e ∈ crosses X.a X.b (fiber k) Z by rw [hc];simp)).2
      have h₄ : e ∈ X.insideAt k x.val := mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,hx.elim (fun he => .inl he.1) (fun he => .inr he.1)⟩,h₃.1,h₃.2.1⟩
      have he' := eq_of_subset_of_card_le (inner_mono X.a X.b hm.sub.1 x.val) (h₂.trans dx.symm).le
      have hh := (mem_filter.mp (he' ▸ h₄ : e ∈ Missing.inner X.a X.b Z x.val)).2
      exact (h₃.2.2.mp hh.1) hh.2
    by_cases h₁' : v = y.val
    · subst v
      have h₃ := (mem_filter.mp (show d ∈ crosses X.a X.b (fiber k) Z by rw [hc];simp)).2
      have h₄ : d ∈ X.insideAt k y.val := mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,hy.elim (fun he => .inl he.1) (fun he => .inr he.1)⟩,h₃.1,h₃.2.1⟩
      have he' := eq_of_subset_of_card_le (inner_mono X.a X.b hm.sub.1 y.val) (h₂.trans dy.symm).le
      have hh := (mem_filter.mp (he' ▸ h₄ : d ∈ Missing.inner X.a X.b Z y.val)).2
      exact (h₃.2.2.mp hh.1) hh.2
    have hh := h v hv h₁ h₁'
    unfold Accounts.Active at hh
    simp_rw [heq _ hv h₁ h₁'] at hh
    exact hh hs

end Gap.Ear.Wiring
