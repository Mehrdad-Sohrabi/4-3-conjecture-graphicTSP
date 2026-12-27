import Gap.SourceGroupedFare
import Gap.RingOffsite

/-! The complement of an inactive shore may have two exits at the
same vertex. The final vertex then has a safe pair instead of a
reserved singleton. -/
namespace Gap.Accounts
open Finset Labelled Missing Assembly Circle.Stem
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : SimpleGraph V} {a b : E → V} {rank : V → ℕ} {S R H : Finset V}
  {s t : V}

variable {A D : E → V} {Z : Finset V} {f : V → ℕ}

omit [Fintype V] in
lemma complement_paired (hg : ∀ e, G.Adj (a e) (b e)) (hn : Separation.Nonseparable (induced a b S))
    (hs : s ∈ Z) (hf : Flip a b A D S)
    (he : exits A t = ports a b S t)
    (hnxt : ∀ v ∈ S, v ≠ t → ∃ e ∈ exits A v, D e ∈ S)
    (hpr : ∀ v ∈ S, v ≠ t → v ≠ s → ∃ e ∈ Missing.inner A D S v, D e = v)
    (hd : ∀ v ∈ S \ Z, v ≠ t → (Missing.inner a b S v).card + (ports a b S v).card ≤ 3)
    (hlast : (ports a b S t).card = 2 ∧ Safe a b t (fun e => decide (e ∈ ports a b S t))) :
    Ready A D (S \ Z) (rootSet A t) ∅ := by
  intro v hv'
  obtain ⟨hv,hvz⟩ := mem_sdiff.mp hv'
  by_cases hvt : v = t
  · subst v
    have hh : (exits A t).card = 2 := he ▸ hlast.1
    refine ⟨by by_cases hx : exits A t = ∅ <;> simp [rootSet,hx],by omega,?_⟩
    exact fun _ => ⟨ports a b S t,hlast.1,he.ge,hf.safe hlast.2⟩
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


theorem split_paired {cost : ℝ} (hg : ∀ e, G.Adj (a e) (b e))
    (ho : Descends a b S rank) (hlevel : ∀ v ∈ S, ∀ w ∈ S, rank v = rank w)
    (hn : Separation.Nonseparable (induced a b S))
    (hz : Z ⊆ S) (hs : s ∈ Z) (ht : t ∈ S) (ht' : t ∉ Z)
    (hc : (crosses a b S Z).card ≤ 2)
    (hd : ∀ v ∈ S \ Z, v ≠ t → (Missing.inner a b S v).card + (ports a b S v).card ≤ 3)
    (hlast : (ports a b S t).card = 2 ∧ Safe a b t (fun e => decide (e ∈ ports a b S t)))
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
    · have hready := complement_paired hg hn hs hf he hnext hprev hd hlast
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

variable {e d : E}

theorem shore_paired (hg : ∀ e, G.Adj (a e) (b e))
    (ho : Descends a b S rank) (hlevel : ∀ v ∈ S, ∀ w ∈ S, rank v = rank w)
    (hn : Separation.Nonseparable (induced a b S))
    (hz : Z ⊆ S) (hZ : Separation.Nonseparable (induced a b Z))
    (ht : t ∈ S) (ht' : t ∉ Z)
    (hcut : crosses a b S Z = {e,d}) (haway : ∀ e, a e ∈ Z → b e ∈ S)
    (hd : ∀ v ∈ S \ Z, v ≠ t → (Missing.inner a b S v).card + (ports a b S v).card ≤ 3)
    (hlast : (ports a b S t).card = 2 ∧ Safe a b t (fun e => decide (e ∈ ports a b S t)))
    (hR : R = if ports a b S t = ∅ then {t} else ∅)
    (hdeg : ∀ v ∈ Z, (Missing.inner a b Z v).card ≤ 3)
    {x y : ↥Z} (hx : OuterSite a b Z e x.val) (hy : OuterSite a b Z d y.val)
    (hne : x ≠ y)
    (hex : (Missing.inner a b Z x.val).card = 2) (hdy : (Missing.inner a b Z y.val).card = 2)
    (ha : ∀ v ∈ Z, v ≠ x.val → v ≠ y.val → Active a b Z v → (Missing.inner a b Z v).card = 2)
    (hpair : (∀ v ∈ Z, v ≠ x.val → v ≠ y.val → ¬ Active a b Z v) → StrictPair G Z x y) :
    GateCan G a b S R rank (4 * (S.card : ℝ) - 4 * R.card) := by
  have hc : (crosses a b S Z).card ≤ 2 := by
    rw [hcut]
    exact card_le_two
  have h₀ : 4 * (S.card : ℝ) - 4 * R.card =
      4 * (Z.card : ℝ) + (4 * ((S \ Z).card : ℝ) - 4 * R.card) := by
    have h := card_le_card hz
    rw [card_sdiff_of_subset hz,Nat.cast_sub h]
    ring
  rw [h₀]
  apply split_paired hg ho hlevel hn hz x.property ht ht' hc hd hlast hR
  intro A D hf hdir hdown
  have hh (f) (h : f ∈ ({e,d} : Finset E)) : a f ∈ S ∧ b f ∈ S := by
    rw [← hcut] at h
    obtain ⟨_,h₁,h₂,_⟩ := mem_filter.mp h
    exact ⟨h₁,h₂⟩
  obtain ⟨hx',hb,_⟩ := outward (v:=x) hf hdir (hh _ (by simp)) hx
  obtain ⟨hy',_,_⟩ := outward (v:=y) hf hdir (hh _ (by simp)) hy
  have hn' : Separation.Nonseparable (induced A D S) := by
    exact ⟨fun i he => (hf.host hg i.val).ne (congrArg Subtype.val he),
      by rw [graph_flip hf]; exact hn.connected,by rw [graph_flip hf]; exact hn.noCut⟩
  have hZ' : Separation.Nonseparable (induced A D Z) := by
    exact ⟨fun i he => (hf.host hg i.val).ne (congrArg Subtype.val he),
      by rw [graph_flip hf]; exact hZ.connected,by rw [graph_flip hf]; exact hZ.noCut⟩
  have hout := (crossing_out hf hz hdir haway).trans hcut
  apply gate_inside (hf.host hg) hdown hn' hz hZ' _ hout hb hx' hy' hne
  · rwa [inner_flip hf]
  · rwa [inner_flip hf]
  · intro v hv h₁ h₂ hv'
    rw [inner_flip hf]
    exact ha v hv h₁ h₂ ((active_flip hf v).mp hv')
  · intro h
    exact hpair fun v hv h₁ h₂ hh => h v hv h₁ h₂ ((active_flip hf v).mpr hh)
  · intro v hv
    rw [inner_flip hf]
    exact hdeg v hv

end
end Gap.Accounts
