import Gap.AccountsShore

/-! # The price of a two-edge shore with two distinct terminals -/
namespace Gap.Accounts
open Finset Labelled Missing Assembly Circle.Stem
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : SimpleGraph V} {a b : E → V} {rank : V → ℕ} {S R H : Finset V}
  {s t : V}

variable {A D : E → V} {Z : Finset V} {e d : E}

omit [Fintype V] in
lemma split_available (hg : ∀ e, G.Adj (a e) (b e))
    (hn : Separation.Nonseparable (induced a b S))
    (hz : Z ⊆ S) (he : a e ∈ Z) (he' : b e ∈ S) (he₀ : b e ∉ Z)
    (h : (Missing.inner a b Z (a e)).Nonempty) :
    Safe a b (a e) (fun f => decide (f ∈ Missing.inner a b Z (a e))) := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨hi,hu,hv⟩ := mem_filter.mp hf
  have touch : ∃ i ∈ Z, i ≠ a e ∧ Touch a b (a e) f i := by
    rcases (mem_filter.mp hi).2 with hu'|hv'
    · exact ⟨_,hv,hu' ▸ (hg f).ne.symm,.inl ⟨hu',rfl⟩⟩
    · exact ⟨_,hu,hv' ▸ (hg f).ne,.inr ⟨hv',rfl⟩⟩
  obtain ⟨i,hi,hi',ht⟩ := touch
  have hf' : Flip a b a b S := fun _ => .inl ⟨rfl,rfl⟩
  exact ⟨f,e,i,b e,decide_eq_true hf,decide_eq_false (fun hm => he₀ (mem_filter.mp hm).2.2),
    ht,.inl ⟨rfl,rfl⟩,hf'.bypass hn _ (hz he) _ (hz hi) _ he' hi' (hg e).ne.symm⟩

omit [Fintype V] in
lemma two_ports (hout : outgoing a b Z = {e,d}) (hne : a e ≠ a d)
    (v : V) (hv : v ∈ Z) :
    ports a b Z v ⊆ {e,d} ∧ (ports a b Z v).card ≤ 1 := by
  have hs : ports a b Z v ⊆ {e,d} := by
    rw [← hout]
    intro f hf
    obtain ⟨_,ha,hb⟩ := mem_filter.mp hf
    exact mem_filter.mpr ⟨mem_univ _,ha.symm ▸ hv,hb⟩
  refine ⟨hs,card_le_one.mpr ?_⟩
  intro x hx y hy
  have hx' := (mem_filter.mp hx).2.1
  have hy' := (mem_filter.mp hy).2.1
  have h₁ := hs hx
  have h₂ := hs hy
  simp only [mem_insert,mem_singleton] at h₁ h₂
  grind

lemma third (hg : ∀ e, G.Adj (a e) (b e))
    (ho : Descends a b Z rank)
    (hn : Separation.Nonseparable (induced a b Z))
    (hdeg : ∀ v ∈ Z, (Missing.inner a b Z v).card ≤ 3)
    (hout : outgoing a b Z = {e,d}) (hne : a e ≠ a d)
    (hd : (Missing.inner a b Z (a d)).card = 2)
    (hs : s ∈ Z) (hs₁ : s ≠ a e) (hs₂ : s ≠ a d) (hs₃ : (Missing.inner a b Z s).card = 2)
    (hH : H ⊆ Z) (hsrc : s ∉ H → Safe a b s (fun f => decide (f ∈ Missing.inner a b Z s))) :
    GateCan G a b Z ∅ rank (4 * (Z.card : ℝ) + 2 * H.card) := by
  have he : e ∈ outgoing a b Z := by rw [hout]; simp
  have ht := (mem_filter.mp he).2.1
  have hp : (ports a b Z (a e)).Nonempty :=
    ⟨e,mem_filter.mpr ⟨mem_univ _,rfl,(mem_filter.mp he).2.2⟩⟩
  have hzero (v) (hv : v ∈ Z) (hx : v ≠ a e) (hy : v ≠ a d) : ports a b Z v = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro f hf
    have hh := (two_ports hout hne _ hv).1 hf
    have h := (mem_filter.mp hf).2.1
    simp only [mem_insert,mem_singleton] at hh
    grind
  have h₁ (v) (hv : v ∈ Z) (hx : v ≠ a e) : (ports a b Z v).card ≤ 1 ∧
      (v ∉ H → (Missing.inner a b Z v).card + (ports a b Z v).card ≤ 3) := by
    have hc := (two_ports hout hne v hv).2
    refine ⟨hc,fun _ => ?_⟩
    by_cases hy : v = a d
    · subst v; omega
    rw [hzero v hv hx hy,card_empty,add_zero]
    exact hdeg v hv
  have hl := (two_ports hout hne _ ht).2
  have h := sites hg ho hn hs ht hs₁ hH hdeg (hzero _ hs hs₁ hs₂)
    (fun hh => ⟨hs₃,hsrc hh⟩) h₁ (by omega) (by intro h; omega)
  simp only [ite_eq_right hp.ne_empty,card_empty,Nat.cast_zero,mul_zero,sub_zero] at h
  exact h.gate

def Active (a b : E → V) (Z : Finset V) (v : V) :=
  Safe a b v (fun f => decide (f ∈ Missing.inner a b Z v))

def StrictPair (G : SimpleGraph V) (Z : Finset V) (x y : ↥Z) :=
  ∃ c o, Tour (Blocks.part G Z) c ∧ OpenTour (Blocks.part G Z) x y o ∧
    length c + 2 * length o ≤ 4 * (Z.card : ℝ) - 6

lemma gate_inside (hg : ∀ e, G.Adj (a e) (b e)) (ho : Descends a b Z rank)
    (hn : Separation.Nonseparable (induced a b S))
    (hz : Z ⊆ S) (hZ : Separation.Nonseparable (induced a b Z))
    (hdeg : ∀ v ∈ Z, (Missing.inner a b Z v).card ≤ 3)
    (hout : outgoing a b Z = {e,d}) (hother : b e ∈ S)
    {x y : ↥Z} (hx : a e = x.val) (hy : a d = y.val) (hne : x ≠ y)
    (hex : (Missing.inner a b Z x.val).card = 2) (hdy : (Missing.inner a b Z y.val).card = 2)
    (ha : ∀ v ∈ Z, v ≠ x.val → v ≠ y.val → Active a b Z v → (Missing.inner a b Z v).card = 2)
    (hpair : (∀ v ∈ Z, v ≠ x.val → v ≠ y.val → ¬ Active a b Z v) → StrictPair G Z x y) :
    GateCan G a b Z ∅ rank (4 * (Z.card : ℝ)) := by
  have hd : a e ≠ a d := fun h => hne (Subtype.ext (hx.symm.trans (h.trans hy)))
  by_cases h : ∀ v ∈ Z, v ≠ x.val → v ≠ y.val → ¬ Active a b Z v
  · obtain ⟨c,o,hc,hop,hprice⟩ := hpair h
    let r (f : E) := decide (f = e)
    have he : e ∈ outgoing a b Z := by rw [hout]; simp
    have h₁ : Active a b Z (a e) :=
      split_available hg hn hz (mem_filter.mp he).2.1 hother (mem_filter.mp he).2.2
        (card_pos.mp (by rw [hx,hex]; decide))
    rw [hx] at h₁
    apply (terminal (u:=x) (w:=y) (K:=Blocks.part G Z) (r:=r) hg ho ⟨e,he,by simp [r]⟩
      (fun _ _ h => h) hne h₁ h hc hop).mono
    have hed : e ≠ d := fun he => hd (congrArg a he)
    rw [hout,sum_pair hed]
    norm_num [price,r,hed.symm]
    linarith
  push Not at h
  obtain ⟨v,hv,h₁,h₂,hv'⟩ := h
  have hq := third (H:=∅) hg ho hZ hdeg hout hd (hy.symm ▸ hdy) hv (hx.symm ▸ h₁)
    (hy.symm ▸ h₂) (ha v hv h₁ h₂ hv') (empty_subset _) (fun _ => hv')
  simpa only [card_empty,Nat.cast_zero,mul_zero,add_zero] using hq

omit [Fintype V] [DecidableEq E] in
lemma inner_flip (hf : Flip a b A D S) (v : V) :
    Missing.inner A D Z v = Missing.inner a b Z v := by
  ext e
  simp only [Missing.inner,inc,mem_filter,mem_univ,true_and]
  specialize hf e
  grind

omit [Fintype V] in
lemma active_flip (hf : Flip a b A D S) (v : V) :
    Active A D Z v ↔ Active a b Z v := by
  have hr : Flip A D a b S := by intro e; specialize hf e; grind
  unfold Active
  rw [inner_flip hf]
  exact ⟨hr.safe,hf.safe⟩

omit [DecidableEq V] [Fintype E] [Fintype V] [DecidableEq E] in
lemma graph_flip (hf : Flip a b A D S) :
    Separation.graph (induced A D Z) = Separation.graph (induced a b Z) := by
  ext i j
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨e,he⟩
    have hh := hf e.val
    have hx := e.property
    have h₁ : a e.val ∈ Z ∧ b e.val ∈ Z := by grind
    refine ⟨⟨e.val,h₁⟩,?_⟩
    simp only [Links.Ends.joins,induced,Subtype.ext_iff] at he ⊢
    grind
  · rintro ⟨e,he⟩
    have hh := hf e.val
    have hx := e.property
    have h₁ : A e.val ∈ Z ∧ D e.val ∈ Z := by grind
    refine ⟨⟨e.val,h₁⟩,?_⟩
    simp only [Links.Ends.joins,induced,Subtype.ext_iff] at he ⊢
    grind

end
end Gap.Accounts
