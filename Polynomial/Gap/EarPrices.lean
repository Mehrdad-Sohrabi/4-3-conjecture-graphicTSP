import Gap.EarThrough

/-! # Per-member prices after an arbitrary mixed ear construction -/
noncomputable section
namespace Gap.Ear.Wiring
open Finset Labelled Accounts Missing Contraction Assembly
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {C : Cover G} (X : Wiring C.packing G) (k : C.Piece)

theorem circle (hk : C.circlePart k) (hd : X.Down k)
    {R : Finset V} (r : X.Wire → Bool)
    (hr : Disjoint (fiber k) R → ∃ e ∈ X.outs k, r e = true) :
    GateCan G X.a X.b (fiber k) R X.level
      (base k - 4 + ∑ e ∈ X.outs k, price r e) := by
  have hi (v : V) (hv : v ∈ fiber k) : (X.insideAt k v).card = 2 := by
    rw [insideAt,X.inner_card k _ hv,hk.1 _ hv]
  have hc : (X.J k).card = (fiber k).card := internal_count (fun e => (X.physical e).ne) hi
  apply Can.gate
  refine ⟨fun _ => ∅,by simp [Legal],?_⟩
  intro I inst p B hw _
  obtain ⟨U,hu,hprice⟩ := cycle_bits (J:=X.J k) (by rw [hc];exact hk.2)
    p B hw.pos hw.prob (fun e he => hw.marginal e (mem_filter.mp he).2.1)
  have hp (i : I) (hh : Disjoint (fiber k) R) : ∃ e ∈ X.outs k, 0 < copies r (B i) e := by
    obtain ⟨e,he,h⟩ := hr hh
    exact ⟨e,he,by cases hx : B i e <;> simp [copies,hx,h]⟩
  refine ⟨_,fun i => toggle_local hd (hu i) hi (hp i),?_⟩
  rw [cycle_price hw U r]
  rw [hc] at hprice
  exact add_le_add_left (by unfold base; linarith) _

theorem circle_open (hk : C.circlePart k) (hd : X.Down k)
    (hl : 1 ≤ (X.outs k).card) :
    X.pay k (base k + 2 * ((X.outs k).card - 1 : ℕ)) := by
  obtain ⟨r,hr,hprice⟩ := X.reserve (k:=k) (card_pos.mp hl)
  apply GateCan.mono (X.circle k hk hd r (fun _ => hr))
  rw [hprice,Nat.cast_sub hl,Nat.cast_one]
  linarith

theorem circle_root (hk : C.circlePart k) (he : X.outs k = ∅) (v : V) (hv : v ∈ fiber k) :
    X.RootRule k v := by
  apply GateCan.mono (X.circle k hk (X.closed_down k he) (fun _ => false) (R:={v})
    (fun h => (disjoint_left.mp h hv (mem_singleton_self _)).elim))
  simp [he]

/-- Surcharges in units of two in the numerator. A pair at a plain
    member is free when the earlier and later labels are linked away
    from the member. At a circle and at a plain member the first exit
    is always free. -/
def extra : ℕ :=
  if C.Ordinary k then 0 else
  if Contraction.Plain k then if X.Through k then 0 else (X.outs k).card - 1
  else if C.circlePart k then (X.outs k).card - 1 else (X.outs k).card - 1 + 1

theorem open_price (ho : ¬ C.Ordinary k) (hd : X.Down k)
    (hl : 1 ≤ (X.outs k).card) (hu : (X.outs k).card ≤ 2) :
    X.pay k (base k + 2 * X.extra k) := by
  unfold extra
  rw [ite_eq_right ho]
  by_cases hp : Contraction.Plain k
  · rw [ite_eq_left hp]
    split
    · rename_i h
      rw [Nat.cast_zero,mul_zero,add_zero]
      exact X.plain_through hp hd hl hu h
    exact X.plain_open k hp hd hl hu
  rw [ite_eq_right hp]
  split
  · rename_i hc
    exact X.circle_open k hc hd hl
  rw [Nat.sub_add_cancel hl]
  exact X.body_open k C.subcubic hp hd hl hu

theorem root_price (he : X.outs k = ∅) (v : V) (hv : v ∈ fiber k) :
    GateCan G X.a X.b (fiber k) {v} X.level (base k - 4 + 2 * X.extra k) := by
  by_cases ho : C.Ordinary k
  · simpa [extra,ho,RootRule] using X.root k ho he _ hv
  by_cases hp : Contraction.Plain k
  · simpa [extra,ho,hp,he,RootRule] using X.plain_root k he hp _ hv
  by_cases hc : C.circlePart k
  · simpa [extra,ho,hp,hc,he,RootRule] using X.circle_root k hc he _ hv
  simpa [extra,ho,hp,hc,he] using X.nonplain_root k C.subcubic he hp _ hv

end Gap.Ear.Wiring
