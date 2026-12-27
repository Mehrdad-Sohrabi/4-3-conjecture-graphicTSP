import Gap.EarLayerRoot
import Gap.PivotForced

/-! # Zero surcharge at all ordinary pieces and all unfunded plain pieces -/
noncomputable section
namespace Gap.Ear.Wiring
open Finset Links Labelled Contraction Accounts Cover Slots
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {C : Cover G} {X : Wiring C.packing G} {k r : C.Piece}

lemma noncut_exterior (h : Contraction.Noncut (Contraction.graph C.packing G) k) :
    Contraction.Noncut (Separation.graph C.exterior) k := by
  intro S hS hn he
  obtain ⟨a,ha,b,hb,hne,h⟩ := h S hS hn he
  exact ⟨_,ha,_,hb,hne,host_adj h⟩

lemma plain_costly (hg : TwoConnected G) (hp : Contraction.Plain k) (ha : C.allowance k = 0) :
    Layer.Frame.costly C.exterior (prescribed C.packing) C.mandatory k := by
  refine .inr ⟨noncut_exterior (Contraction.noncut hg hp),?_⟩
  have hh : 2 - (neigh (prescribed C.packing) k).card ≤ C.allowance k := by
    convert C.plain_allowance hp using 3
    ext x; simp
  have he : 2 ≤ (neigh (prescribed C.packing) k).card := by omega
  convert he using 1

lemma GoodAt.nonring (h : X.GoodAt k) (hc : (X.outs k).card = 2)
    (hp : ¬Contraction.Plain k) (hr : ¬C.RingMember k) :
    X.Through k ∨ (¬C.Ordinary k ∧ ¬Contraction.Plain k ∧ X.Separate k) :=
  h.2.2.2 hc (.inl fun hh => hr (C.mandatory_ring k hh hp))

lemma GoodAt.paid_cycle (h : X.GoodAt k) (hp : ¬Contraction.Plain k)
    (hr : ¬C.RingMember k) (ho : ¬C.Ordinary k) :
    X.pay k (base k + 2 * C.allowance k) := by
  have hcl := C.cycle_piece hp hr
  have hh := C.paid_allowance (A:=k) (fun hd => ho ⟨hcl,hd,C.ordinary _ hcl hd⟩)
  have inflate (h : X.pay k (base k + 2)) : X.pay k (base k + 2 * C.allowance k) := by
    have h1 : (1 : ℝ) ≤ C.allowance k := by exact_mod_cast hh
    exact h.mono (by linarith)
  have hs (hh : X.Separate k) := inflate (X.cycle_one k hr hp h.1 h.2.1 h.2.2.1 hh)
  rcases X.together_or_separate k h.2.2.1 with hsep|⟨v,hv,hv'⟩
  · exact hs hsep
  rcases h.nonring hv'.1 hp hr with ht|⟨_,_,hsep⟩
  · exact inflate (X.together_light hp h.1 hv' ht hv)
  exact hs hsep

lemma GoodAt.rate_nonring (h : X.GoodAt k) (hg : TwoConnected G) (hr : ¬C.RingMember k) :
    X.Rate k ∅ (base k + 2 * C.allowance k) := by
  have ⟨hd,hl,hu,he⟩ := h
  by_cases ho : C.Ordinary k
  · by_cases hc : (X.outs k).card = 2
    · have ht := (h.nonring hc (not_plain ho) hr).resolve_right (fun hh => hh.1 ho)
      exact (X.ordinary_rate ho hd hc ht).mono (by simp)
    left
    apply GateCan.mono (X.circle_open k (Installed.closed_circle X ho) hd hl)
    gcongr
    omega
  left
  by_cases hp : Contraction.Plain k
  · apply GateCan.mono (X.open_price _ ho hd hl hu)
    gcongr
    rw [extra,ite_eq_right ho,ite_eq_left hp]
    by_cases hc : (X.outs k).card = 2 ∧ C.allowance k = 0
    · have ht := (he hc.1 (plain_costly hg hp hc.2)).resolve_right (fun h => h.2.1 hp)
      rw [ite_eq_left ht]
      omega
    split <;> omega
  exact h.paid_cycle hp hr ho

lemma GoodAt.layer_rate (h : X.GoodAt k) (hg : TwoConnected G) (hne : k ≠ r) :
    X.Rate k ∅ (base k + 2 * (C.allowance k + ringCharge (C:=C) r k : ℕ)) := by
  by_cases hr : C.RingMember k
  · have ho : ¬C.Ordinary k := fun h => no_ring_ordinary h hr
    have hp : ¬Contraction.Plain k := by
      obtain ⟨v,hv,hc⟩ := hr
      exact fun h => C.plain_off_ring (hv.symm ▸ h) hc
    left
    apply GateCan.mono (X.open_price _ ho h.1 h.2.1 h.2.2.1)
    gcongr
    rw [ringCharge,ite_eq_left hr,ite_eq_right hne,extra,ite_eq_right ho,ite_eq_right hp]
    have := h.2.2.1
    split <;> omega
  rw [ringCharge,ite_eq_right hr,add_zero]
  exact h.rate_nonring hg hr

end Gap.Ear.Wiring
