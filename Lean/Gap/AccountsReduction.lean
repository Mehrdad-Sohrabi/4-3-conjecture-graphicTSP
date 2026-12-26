import Gap.AccountsShoreGate

/-! # Two-edge reduction with at most one wide outgoing site -/
namespace Gap.Accounts
open Finset Labelled Missing Assembly Circle.Stem
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : SimpleGraph V} {a b : E → V} {rank : V → ℕ} {S R H : Finset V}
  {s t : V}

variable {A D : E → V} {Z : Finset V} {e d : E}

def OuterSite (a b : E → V) (Z : Finset V) (e : E) (v : V) :=
  (a e = v ∧ b e ∉ Z) ∨ (b e = v ∧ a e ∉ Z)

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
lemma outward (hf : Flip a b A D S)
    (hdir : ∀ e, A e ∈ S → D e ∈ Z → A e ∈ Z)
    (he : a e ∈ S ∧ b e ∈ S) {v : ↥Z} (hx : OuterSite a b Z e v.val) :
    A e = v.val ∧ D e ∈ S ∧ D e ∉ Z := by
  have h := v.property
  unfold OuterSite at hx
  specialize hdir e
  specialize hf e
  grind

omit [Fintype V] [DecidableEq E] in
lemma crossing_out (hf : Flip a b A D S) (hz : Z ⊆ S)
    (hdir : ∀ e, A e ∈ S → D e ∈ Z → A e ∈ Z)
    (haway : ∀ e, a e ∈ Z → b e ∈ S) :
    outgoing A D Z = crosses a b S Z := by
  rw [← cross_flip hf]
  ext e
  simp only [outgoing,crosses,mem_filter,mem_univ,true_and]
  specialize hdir e
  specialize hf e
  specialize haway e
  have h₁ := @hz (A e)
  have h₂ := @hz (D e)
  grind

/-- `x` and `y` are the physical ends of the two boundary labels on the shore.
The outside sink t is free to be cubic. The second outside site, if present,
has at most two internal incidences. The complementary subgraph can have bridges. -/
theorem shore_price (hg : ∀ e, G.Adj (a e) (b e))
    (ho : Descends a b S rank) (hlevel : ∀ v ∈ S, ∀ w ∈ S, rank v = rank w)
    (hn : Separation.Nonseparable (induced a b S))
    (hz : Z ⊆ S) (hZ : Separation.Nonseparable (induced a b Z))
    (ht : t ∈ S) (ht' : t ∉ Z)
    (hcut : crosses a b S Z = {e,d}) (haway : ∀ e, a e ∈ Z → b e ∈ S)
    (hd : ∀ v ∈ S \ Z, v ≠ t → (Missing.inner a b S v).card + (ports a b S v).card ≤ 3)
    (hlast : (ports a b S t).card ≤ 1)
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
  apply split_rule hg ho hlevel hn hz x.property ht ht' hc hd hlast hR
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
