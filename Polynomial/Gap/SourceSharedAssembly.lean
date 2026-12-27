import Gap.SourceSpreadSites

/-! Price all the other members directly from the old wiring.
The labels added by the parallel triples never meet those members. -/
noncomputable section
namespace Gap.Ear.Wiring
open Finset Slots Labelled Accounts Missing Contraction Source Circle.Stem
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {M G : SimpleGraph V}
    (X : Wiring M G) {k z : Member M}

def neighborPrice (z k : Member M) (R : Finset V) (n : ℕ) :=
  GateCan G (Spread.start X.a X.b (fiber z)) (Spread.stop X.a X.b (fiber z))
    (fiber k) R X.level (base k + 2 * n - 4 * R.card)

omit [DecidableEq V] in
lemma apart_fiber (h : k ≠ z) : Disjoint (fiber k) (fiber z) :=
  disjoint_left.mpr fun _ hk hz => h ((mem_fiber.mp hk).symm.trans (mem_fiber.mp hz))

lemma plain_neighbor (hk : k ≠ z) (hp : Contraction.Plain k)
    (ho : X.Down k) (hu : (X.outs k).card ≤ 2)
    (v : V) (hv : v ∈ fiber k) (n : ℕ)
    (hx : (X.outs k).card = 2 → X.Through k ∨ 1 ≤ n) :
    X.neighborPrice z k (if X.outs k = ∅ then {v} else ∅) n := by
  let A := Spread.start X.a X.b (fiber z)
  let D := Spread.stop X.a X.b (fiber z)
  let R : Finset V := if X.outs k = ∅ then {v} else ∅
  let H := if n = 0 then ∅ else fiber k
  have he (e) : G.Adj (A e) (D e) := X.physical (Spread.origin e)
  have hf : Flip A D A D (fiber k) := fun _ => .inl ⟨rfl,rfl⟩
  have hr : R ⊆ fiber k := by unfold R;split <;> simp [hv]
  have hh : H ⊆ fiber k := by unfold H;split <;> simp
  have hsingle : fiber k = {v} := by
    ext i
    exact ⟨fun h => mem_singleton.mpr (hp _ _ (mem_fiber.mp h) (mem_fiber.mp hv)),
      fun h => (mem_singleton.mp h).symm ▸ hv⟩
  have hn (e) (ha : A e ∈ fiber k) (hb : D e ∈ fiber k) : False :=
    (he e).ne (hp _ _ (mem_fiber.mp ha) (mem_fiber.mp hb))
  have hout : Labelled.exits A v = (X.outs k).image Sum.inl := by
    ext e
    rw [Labelled.exits,mem_filter]
    cases e with
    | inl e =>
      rw [Sum.inl_injective.mem_finset_image,outs,outgoing,mem_filter]
      have hn' : X.a e ∈ fiber k → X.b e ∉ fiber k := hn (.inl e)
      simp only [mem_univ,true_and]
      exact ⟨fun he => ⟨(show X.a e = v from he).symm ▸ hv,
        hn' ((show X.a e = v from he).symm ▸ hv)⟩,fun h =>
        hp _ _ (mem_fiber.mp h.1) (mem_fiber.mp hv)⟩
    | inr e =>
      have ht : X.a e.1.val ≠ v := fun h =>
        disjoint_left.mp (apart_fiber hk) hv (h ▸ e.1.property.1)
      simp [A,Spread.start,Spread.origin,ht]
  have ready : Missing.Ready A D (fiber k) R H := by
    intro w hw
    rw [hp _ _ (mem_fiber.mp hw) (mem_fiber.mp hv)]
    have hc : (Labelled.exits A v).card = (X.outs k).card := by
      rw [hout,card_image_of_injective _ Sum.inl_injective]
    refine ⟨by rw [hout];by_cases h : X.outs k = ∅ <;> simp [R,h],by omega,?_⟩
    intro hw'
    have hzero : n = 0 := by
      by_contra h
      rw [ite_eq_left (show v ∈ H by simp [H,h,hv])] at hw'
      omega
    have hthrough := (hx (by omega)).resolve_right (by omega)
    refine ⟨_,by omega,Subset.rfl,Spread.safe_set (X.through_safe hp hthrough v hv) ?_⟩
    intro e
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,decide_eq_true_eq,hout,Sum.inl_injective.mem_finset_image]
  have hp' := Accounts.ordered he (Spread.down _ ho) hf ready hr hh
    (fun _ => 0) (fun e ha hb => (hn e ha hb).elim)
  apply GateCan.mono hp'.gate
  have hn' : (H.card : ℝ) ≤ n := by
    exact_mod_cast (show H.card ≤ n by unfold H;split <;> simp [hsingle];omega)
  unfold base
  change _ ≤ 4 * ((fiber k).card : ℝ) + 2 * n - 4 * R.card
  linarith

structure OrderedNeighbor (k : Member M) (R : Finset V) (n : ℕ) : Prop where
  desc : X.Down k
  witness : ∃ s ∈ fiber k, ∃ t ∈ fiber k, ∃ H ⊆ fiber k,
    s ≠ t ∧ H.card ≤ n ∧ Missing.ports X.a X.b (fiber k) s = ∅ ∧
    (s ∉ H → (X.insideAt k s).card = 2 ∧ X.Active k s) ∧
    (∀ v ∈ fiber k, v ≠ t → (Missing.ports X.a X.b (fiber k) v).card ≤ 1 ∧
      (v ∉ H → (X.insideAt k v).card + (Missing.ports X.a X.b (fiber k) v).card ≤ 3)) ∧
    (Missing.ports X.a X.b (fiber k) t).card ≤ 2 ∧
    ((Missing.ports X.a X.b (fiber k) t).card = 2 →
      t ∈ H ∨ Safe X.a X.b t (fun e => decide (e ∈ Missing.ports X.a X.b (fiber k) t))) ∧
    (if Missing.ports X.a X.b (fiber k) t = ∅ then {t} else ∅) = R

lemma ordered_neighbor (hs : Subcubic M) (hk : k ≠ z)
    {R : Finset V} {n : ℕ} (h : X.OrderedNeighbor k R n) : X.neighborPrice z k R n := by
  obtain ⟨s,hs',t,ht,H,hH,hst,hc,hz,hsrc,hw,hl,he,rfl⟩ := h.witness
  have hnp : ¬ Contraction.Plain k := fun h =>
    hst (h _ _ (mem_fiber.mp hs') (mem_fiber.mp ht))
  have hp := Spread.sites (apart_fiber hk) X.physical h.desc (X.member k hs (three k hnp))
    hs' ht hst hH (X.small k hs) hz hsrc hw hl he
  have hle : 4 * ((fiber k).card : ℝ) + 2 * H.card ≤ base k + 2 * n := by
    unfold base
    gcongr
  unfold neighborPrice
  obtain ⟨P,hP,hM⟩ := hp
  refine ⟨P,?_,?_⟩
  · convert hP using 1
  intro I f w B hw he
  obtain ⟨m,hm,hm'⟩ := hM w B hw he
  exact ⟨m,hm,hm'.trans (sub_le_sub_right hle _)⟩

end Gap.Ear.Wiring
