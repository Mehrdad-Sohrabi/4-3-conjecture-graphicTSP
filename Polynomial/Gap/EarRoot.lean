import Gap.EarExtend

/-! # A single arbitrary reached member

A nonplain root uses the bipolar ordering with one extra source.
A plain root has no internal charges.
-/
noncomputable section
namespace Gap.Ear.Wiring
open Finset Labelled Accounts Missing Contraction Slots
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {M G : SimpleGraph V}
  (X : Wiring M G) (k : Member M)

lemma no_exits (he : X.outs k = ∅) (e : X.Wire) (ha : X.a e ∈ fiber k) :
    X.b e ∈ fiber k := by
  by_contra hb
  have hx : e ∈ X.outs k := mem_filter.mpr ⟨mem_univ _,ha,hb⟩
  rw [he] at hx
  contradiction

lemma no_ports (he : X.outs k = ∅) {v : V} (hv : v ∈ fiber k) :
    Missing.ports X.a X.b (fiber k) v = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro e hx
  obtain ⟨_,ha,hb⟩ := mem_filter.mp hx
  exact hb (X.no_exits k he e (ha.symm ▸ hv))

lemma closed_down (he : X.outs k = ∅) : X.Down k :=
  fun e ha hb => (hb (X.no_exits k he e ha)).elim

theorem plain_root (he : X.outs k = ∅) (hk : Contraction.Plain k)
    (v : V) (hv : v ∈ fiber k) : X.RootRule k v := by
  have hs : fiber k = {v} := by
    ext w
    exact ⟨fun hw => mem_singleton.mpr (hk _ _ (mem_fiber.mp hw) (mem_fiber.mp hv)),
      fun h => by rw [mem_singleton.mp h]; exact hv⟩
  have hn (e : X.Wire) (ha : X.a e ∈ fiber k) (hb : X.b e ∈ fiber k) : False :=
    (X.physical e).ne (hk _ _ (mem_fiber.mp ha) (mem_fiber.mp hb))
  have hz : Labelled.exits X.a v = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e hh
    have ha := (mem_filter.mp hh).2
    have hm : X.a e ∈ fiber k := by rwa [ha]
    exact hn _ hm (X.no_exits k he _ hm)
  have hf : Flip X.a X.b X.a X.b (fiber k) := fun _ => .inl ⟨rfl,rfl⟩
  have hr : Missing.Ready X.a X.b (fiber k) {v} ∅ := by
    intro w hw
    rw [hk _ _ (mem_fiber.mp hw) (mem_fiber.mp hv)]
    simp [hz]
  have h := Accounts.ordered X.physical (X.closed_down k he) hf hr
    (singleton_subset_iff.mpr hv) (empty_subset _) (fun _ => 0)
    (fun e ha hb => (hn e ha hb).elim)
  exact h.gate.mono (by simp [base])

lemma small (h : Subcubic M) (v : V) (hv : v ∈ fiber k) :
    (X.insideAt k v).card ≤ 3 := by
  rw [insideAt,X.inner_card k v hv]
  exact le_trans (card_le_card (fun _ hm => mem_neigh.mpr (mem_neigh.mp hm).1)) (h v)

lemma three (hk : ¬Contraction.Plain k) : 3 ≤ (fiber k).card := by
  obtain ⟨v,hv⟩ := onto M k
  have h := degree (M:=M) (i:=v) (by rwa [hv])
  have hs : neigh (Contraction.core M) v ⊂ fiber k := by
    refine ⟨fun i hi => mem_fiber.mpr ((internal.mp (mem_neigh.mp hi)).2.symm.trans hv),?_⟩
    exact fun hh => (mem_neigh.mp (hh (mem_fiber.mpr hv))).ne rfl
  exact Nat.lt_of_le_of_lt h (card_lt_card hs)

theorem nonplain_root (hs : Subcubic M) (he : X.outs k = ∅) (hk : ¬Contraction.Plain k)
    (v : V) (hv : v ∈ fiber k) :
    GateCan G X.a X.b (fiber k) {v} X.level (base k - 4 + 2) := by
  have h₃ := three k hk
  obtain ⟨s,hm,hn⟩ : ∃ s ∈ fiber k, s ≠ v := by
    by_contra! hh
    have hh' : fiber k ⊆ {v} := fun x hx => mem_singleton.mpr (hh _ hx)
    have hx := card_le_card hh'
    rw [card_singleton] at hx
    omega
  have h := Accounts.sites X.physical (X.closed_down k he) (X.member k hs h₃)
    hm hv hn (singleton_subset_iff.mpr hm) (X.small k hs) (X.no_ports k he hm)
    (by simp) (fun w hw _ => by
      rw [X.no_ports k he hw,card_empty]
      exact ⟨by decide,fun _ => X.small k hs _ hw⟩)
    (by simp [X.no_ports k he hv]) (by simp [X.no_ports k he hv])
  simp only [X.no_ports k he hv,ite_true,card_singleton,Nat.cast_one] at h
  apply GateCan.mono h.gate
  unfold base
  linarith

end Gap.Ear.Wiring
