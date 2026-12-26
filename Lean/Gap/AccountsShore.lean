import Gap.AccountsRank
import Gap.AccountsTerminal

/-! # Directing a two-edge shore without enumerating the outside bridge chain

An order from inside the shore to an outside sink forces both boundary
labels outwards. An inward label would force a lower outward crossing
and a higher outward crossing. The complement therefore needs no
separate order for each of its bridge components. -/
namespace Gap.Accounts
open Finset Labelled Missing Assembly Circle.Stem
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : SimpleGraph V} {a b : E → V} {rank : V → ℕ} {S R H : Finset V}
  {s t : V}

variable {A D : E → V} {Z : Finset V} {f : V → ℕ}

def crosses (a b : E → V) (S Z : Finset V) :=
  univ.filter (fun e => a e ∈ S ∧ b e ∈ S ∧ (a e ∈ Z ↔ b e ∉ Z))

omit [Fintype V] [DecidableEq E] in
lemma cross_flip (hf : Flip a b A D S) :
    crosses A D S Z = crosses a b S Z := by
  ext e
  simp only [crosses,mem_filter,mem_univ,true_and]
  specialize hf e
  grind

omit [Fintype V] in
theorem force_out (hz : Z ⊆ S) (hs : s ∈ Z) (_ht : t ∈ S) (ht' : t ∉ Z)
    (hc : (crosses a b S Z).card ≤ 2) (hf : Flip a b A D S)
    (hd : ∀ e, A e ∈ S → D e ∈ S → f (D e) < f (A e))
    (hend : exits A t = ports a b S t)
    (hn : ∀ v ∈ S, v ≠ t → ∃ e ∈ exits A v, D e ∈ S)
    (hp : ∀ v ∈ S, v ≠ t → v ≠ s → ∃ e ∈ Missing.inner A D S v, D e = v) :
    ∀ e, A e ∈ S → D e ∈ Z → A e ∈ Z := by
  intro e ha hb
  by_contra he
  have he₀ : A e ≠ t := by
    intro hh
    have hx : e ∈ exits A t := mem_filter.mpr ⟨mem_univ _,hh⟩
    rw [hend] at hx
    have h := (mem_filter.mp hx).2
    have := hf e
    have := hz hb
    grind
  obtain ⟨v,hv,hmin⟩ := exists_min_image Z f ⟨s,hs⟩
  obtain ⟨x,hx,hx'⟩ := hn v (hz hv) (ne_of_mem_of_not_mem hv ht')
  have hvx : A x = v := (mem_filter.mp hx).2
  have hxz : A x ∈ Z := hvx.symm ▸ hv
  have hxlo := hd x (hz hxz) hx'
  have hxout : D x ∉ Z := by
    intro h
    rw [hvx] at hxlo
    exact hxlo.not_ge (hmin _ h)
  let W := (S \ Z).erase t
  have hwe : A e ∈ W := mem_erase.mpr ⟨he₀,mem_sdiff.mpr ⟨ha,he⟩⟩
  obtain ⟨w,hw,hmax⟩ := exists_max_image W f ⟨_,hwe⟩
  obtain ⟨hwt,hw'⟩ := mem_erase.mp hw
  obtain ⟨hws,hwz⟩ := mem_sdiff.mp hw'
  obtain ⟨y,hy,hdy⟩ := hp w hws hwt (ne_of_mem_of_not_mem hs hwz).symm
  obtain ⟨_,hy₁,hy₂⟩ := mem_filter.mp hy
  have hyhi := hd y hy₁ hy₂
  have hyz : A y ∈ Z := by
    by_contra hh
    have hyt : A y ≠ t := by
      intro h
      have ht₀ : y ∈ exits A t := mem_filter.mpr ⟨mem_univ _,h⟩
      rw [hend] at ht₀
      have h₀ := (mem_filter.mp ht₀).2
      specialize hf y
      grind
    have hyw : A y ∈ W := mem_erase.mpr ⟨hyt,mem_sdiff.mpr ⟨hy₁,hh⟩⟩
    rw [hdy] at hyhi
    exact hyhi.not_ge (hmax _ hyw)
  have hxy : x ≠ y := by
    have h₁ := hmin _ hb
    have h₂ := hmax _ hwe
    have h₃ := hd e ha (hz hb)
    intro hh
    rw [← hh,hvx] at hyhi
    rw [← hh] at hdy
    rw [hdy] at hyhi
    omega
  have hex : e ≠ x := fun h => he (h.symm ▸ hxz)
  have hey : e ≠ y := fun h => he (h.symm ▸ hyz)
  have sub : ({e,x,y} : Finset E) ⊆ crosses A D S Z := by
    refine insert_subset (mem_filter.mpr ⟨mem_univ _,ha,hz hb,by tauto⟩)
      (insert_subset (mem_filter.mpr ⟨mem_univ _,hz hxz,hx',by tauto⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _,hy₁,hy₂,?_⟩)))
    rw [hdy]; tauto
  rw [← cross_flip hf] at hc
  have h3 := card_le_card sub
  simp [hex,hey,hxy] at h3
  omega

omit [Fintype V] in
lemma complement_ready (hg : ∀ e, G.Adj (a e) (b e)) (hn : Separation.Nonseparable (induced a b S))
    (hs : s ∈ Z) (hf : Flip a b A D S)
    (he : exits A t = ports a b S t)
    (hnxt : ∀ v ∈ S, v ≠ t → ∃ e ∈ exits A v, D e ∈ S)
    (hpr : ∀ v ∈ S, v ≠ t → v ≠ s → ∃ e ∈ Missing.inner A D S v, D e = v)
    (hd : ∀ v ∈ S \ Z, v ≠ t → (Missing.inner a b S v).card + (ports a b S v).card ≤ 3)
    (hlast : (ports a b S t).card ≤ 1) :
    Ready A D (S \ Z) (rootSet A t) ∅ := by
  intro v hv'
  obtain ⟨hv,hvz⟩ := mem_sdiff.mp hv'
  by_cases hvt : v = t
  · subst v
    have hh : (exits A t).card ≤ 1 := by rwa [he]
    exact ⟨by by_cases hx : exits A t = ∅ <;> simp [rootSet,hx],by omega,by omega⟩
  obtain ⟨e,he',hbes⟩ := hnxt v hv hvt
  have hae : A e = v := (mem_filter.mp he').2
  have hn' : exits A v ≠ ∅ := ne_empty_iff_nonempty.mpr ⟨e,he'⟩
  have hsub : exits A v ⊆ Missing.inner a b S v ∪ ports a b S v := by
    intro k hk
    have ha : A k = v := (mem_filter.mp hk).2
    rw [← hf.inner_eq]
    by_cases hi : D k ∈ S
    · exact mem_union_left _ (mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,.inl ha⟩,ha.symm ▸ hv,hi⟩)
    · specialize hf k
      exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,by grind⟩)
  refine ⟨by simp [rootSet,hn']; split <;> simp [hvt],?_⟩
  obtain ⟨d,hd',hbd⟩ := hpr v hv hvt (ne_of_mem_of_not_mem hs hvz).symm
  have hda := (hf.host hg d).ne
  have had : A d ≠ v := by grind
  have hlt : (exits A v).card < (Missing.inner a b S v ∪ ports a b S v).card := by
    apply card_lt_card
    refine ⟨hsub,fun hs' => had (mem_filter.mp (hs' (mem_union_left _ ?_))).2⟩
    rwa [← hf.inner_eq]
  have hb := (card_union_le _ _).trans (hd v (mem_sdiff.mpr ⟨hv,hvz⟩) hvt)
  simp only [notMem_empty,ite_false]
  refine ⟨by omega,?_⟩
  intro hw
  have hi : D e ≠ v := hae ▸ (hf.host hg e).ne.symm
  have ht' : A d ∈ S := (mem_filter.mp hd').2.1
  refine ⟨exits A v,by omega,Subset.rfl,e,d,D e,A d,decide_eq_true he',
    decide_eq_false (fun hh => had (mem_filter.mp hh).2),.inl ⟨hae,rfl⟩,
    .inr ⟨hbd,rfl⟩,hf.bypass hn v hv _ hbes _ ht' hi had⟩


def splitLevel (S Z : Finset V) (rank : V → ℕ) :=
  refineRank S rank (fun v => decide (v ∈ Z)) Bool.toNat

theorem split_rule {cost : ℝ} (hg : ∀ e, G.Adj (a e) (b e))
    (ho : Descends a b S rank) (hlevel : ∀ v ∈ S, ∀ w ∈ S, rank v = rank w)
    (hn : Separation.Nonseparable (induced a b S))
    (hz : Z ⊆ S) (hs : s ∈ Z) (ht : t ∈ S) (ht' : t ∉ Z)
    (hc : (crosses a b S Z).card ≤ 2)
    (hd : ∀ v ∈ S \ Z, v ≠ t → (Missing.inner a b S v).card + (ports a b S v).card ≤ 3)
    (hlast : (ports a b S t).card ≤ 1)
    (hR : R = if ports a b S t = ∅ then {t} else ∅)
    (inside : ∀ A D, Flip a b A D S → (∀ e, A e ∈ S → D e ∈ Z → A e ∈ Z) →
      Descends A D Z (splitLevel S Z rank) → GateCan G A D Z ∅ (splitLevel S Z rank) cost) :
    GateCan G a b S R rank (cost + (4 * ((S \ Z).card : ℝ) - 4 * R.card)) := by
  obtain ⟨A,D,g,hf,hdn,he,hnext,hprev⟩ := rank_internal hg hn (hz hs) ht
    (ne_of_mem_of_not_mem hs ht')
  change exits A t = ports a b S t at he
  have h₀ := force_out hz hs ht ht' hc hf hdn he hnext hprev
  have h₁ : Descends A D S rank := by
    intro e ha hb
    specialize hf e
    specialize ho e
    grind
  let cells (i : Bool) := if i then Z else S \ Z
  let owner (v : V) := decide (v ∈ Z)
  let roots (i : Bool) : Finset V := if i then ∅ else R
  let c (i : Bool) : ℝ := if i then cost else 4 * ((S \ Z).card : ℝ) - 4 * R.card
  have hmem (v : V) (i : Bool) : v ∈ cells i ↔ v ∈ S ∧ owner v = i := by
    cases i <;> simp [cells,owner]
    exact fun h => hz h
  have hdown (i : Bool) : Descends A D (cells i) (splitLevel S Z rank) := by
    apply finer (f:=Bool.toNat) hmem hlevel h₁ _ i
    intro e ha hb hne
    by_cases h : D e ∈ Z
    · simp [owner,h₀ _ ha h,h] at hne
    have hh : A e ∈ Z := by by_contra hh; simp [owner,h,hh] at hne
    simp [owner,h,hh]
  have hroot : rootSet A t = R := by rw [rootSet,he,hR]
  have hr : R ⊆ S \ Z := by rw [hR]; split <;> simp [ht,ht']
  have hpaid (i : Bool) : GateCan G A D (cells i) (roots i) (splitLevel S Z rank) (c i) := by
    cases i
    · have hready := complement_ready hg hn hs hf he hnext hprev hd hlast
      rw [hroot] at hready
      have hx : Flip A D A D (S \ Z) := fun _ => .inl ⟨rfl,rfl⟩
      have ht₀ := ordered (hf.host hg) (hdown false) hx hready hr (empty_subset _) g (fun e ha hb =>
        hdn e (mem_sdiff.mp ha).1 (mem_sdiff.mp hb).1)
      rw [card_empty,Nat.cast_zero,mul_zero,add_zero] at ht₀
      exact ht₀.gate
    · exact inside A D hf h₀ (hdown true)
  have hh := refine_rule hmem hlevel (root:=roots)
    (R:=R) (fun i => by cases i <;> simp [roots]) hf c hpaid
  rwa [Fintype.sum_bool] at hh

end
end Gap.Accounts
