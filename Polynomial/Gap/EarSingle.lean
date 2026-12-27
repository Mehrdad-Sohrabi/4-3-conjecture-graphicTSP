import Gap.EarChord

/-! # Paying one center

At three effective sites the ordered incidence rule suffices. At two
sites the isolated gate has the required marginal. Its two internal
states come from the actual cycle and, when necessary, a chord.
-/
noncomputable section
namespace Gap.Ear.Wiring
open Finset Labelled Missing Accounts Contraction Assembly
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {M G : SimpleGraph V}
  (X : Wiring M G) {k : Member M}

lemma reserve (hn : (X.outs k).Nonempty) :
    ∃ r : X.Wire → Bool, (∃ e ∈ X.outs k, r e = true) ∧
      ∑ e ∈ X.outs k, price r e = 2 * ((X.outs k).card : ℝ) + 2 := by
  obtain ⟨f,hf⟩ := hn
  let r (e : X.Wire) := decide (e = f)
  have eq (e : X.Wire) : price r e = 2 + if e = f then 2 else 0 := by
    by_cases he : e = f <;> norm_num [price,r,he]
  exact ⟨r,⟨f,hf,by simp [r]⟩,by simp [eq,sum_add_distrib,hf,mul_comm]⟩

lemma gate_pay (W : Wheel G k) (ho : X.Down k) (hn : (X.outs k).Nonempty)
    {p a : Fin (fiber k).card} (hne : p ≠ a) (hp : X.Active k (W.point p))
    (his : ∀ v ∈ fiber k, v ≠ W.point p → v ≠ W.point a → ¬ X.Active k v)
    {c : ℝ} (hshort : W.Affordable p a c) :
    X.pay k (base k - c + (2 * ((X.outs k).card : ℝ) + 2)) := by
  obtain ⟨r,hr,hcost⟩ := X.reserve hn
  obtain ⟨m,hm,he⟩ := W.closed_state
  obtain ⟨n,hno,hval⟩ := hshort
  have hh := Accounts.terminal X.physical ho hr
    (K:=Wheel.localGraph G k) (fun _ _ h => h) (W.atPos.injective.ne hne) hp his hm hno
  apply hh.mono
  change length m + 2 * length n + ∑ e ∈ X.outs k, price r e ≤ _
  rw [hcost,he]
  exact add_le_add_left hval _

lemma ordered_center {C : Cover G} (X : Wiring C.packing G) {k : C.Piece}
    (hk : C.Ordinary k) (ho : X.Down k) {e d : X.Wire} (heq : X.outs k = {e,d})
    (hne : X.a e ≠ X.a d) {v : V} (hv : v ∈ fiber k)
    (hve : v ≠ X.a e) (hvd : v ≠ X.a d) (ha : X.Active k v) :
    X.pay k (base k) := by
  have he : e ∈ X.outs k := heq.symm ▸ mem_insert_self _ _
  have hi := (mem_filter.mp he).2
  let P := Missing.ports X.a X.b (fiber k)
  have sub (i) (h : i ∈ fiber k) (f) (hf : f ∈ P i) : (f = e ∨ f = d) ∧ X.a f = i := by
    obtain ⟨_,hx,hy⟩ := mem_filter.mp hf
    have hmem : f ∈ X.outs k := mem_filter.mpr ⟨mem_univ _,hx.symm ▸ h,hy⟩
    rw [heq,mem_insert,mem_singleton] at hmem
    exact ⟨hmem,hx⟩
  have hb (i) (h : i ∈ fiber k) : (P i).card ≤ 1 := by
    apply card_le_one.mpr
    intro f hf g hg
    have h₁ := sub _ h f hf
    have h₂ := sub _ h g hg
    grind
  have hs : P v = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr ?_
    intro f hf
    have h := sub _ hv f hf
    grind
  have hne' : P (X.a e) ≠ ∅ := ne_empty_iff_nonempty.mpr
    ⟨e,mem_filter.mpr ⟨mem_univ _,rfl,hi.2⟩⟩
  have hn := X.member k C.subcubic (le_trans (by decide) (C.ordinary_size hk))
  have hw (i) (h : i ∈ fiber k) : (X.insideAt k i).card ≤ 3 := by rw [X.one hk _ h];decide
  have ht := Accounts.sites X.physical ho hn hv hi.1 hve (empty_subset _)
    hw hs (fun _ => ⟨X.one hk _ hv,ha⟩)
    (fun i h _ => ⟨hb _ h,fun _ => by
      change (X.insideAt k i).card + (P i).card ≤ 3
      rw [X.one hk _ h]
      have := hb i h
      omega⟩)
    ((hb _ hi.1).trans (by decide))
    (fun hh => False.elim ((show (P (X.a e)).card ≠ 2 by have := hb _ hi.1; omega) hh))
  dsimp only at ht
  change Missing.ports X.a X.b (fiber k) (X.a e) ≠ ∅ at hne'
  simp only [ite_eq_right hne',card_empty,Nat.cast_zero,mul_zero,add_zero,sub_zero] at ht
  exact ht.gate

lemma center_rule {C : Cover G} (X : Wiring C.packing G) {k : C.Piece} (hk : C.Ordinary k)
    (e d : ↥X.labels) (ho : X.Down k) (heq : X.outs k = {.inr e,.inr d})
    (h : X.PairAt C.coordinates k e d) : X.pay k (base k) := by
  let W := C.ordinary_wheel hk
  let p := W.port e.val
  let a := W.port d.val
  unfold PairAt at h
  rw [C.coordinates_ordinary hk] at h
  obtain ⟨hne,hp,_,ha⟩ := h
  have he : part C.packing (X.start e) = k := (X.outgoing_iff k).mp (by rw [heq];simp)
  have hd : part C.packing (X.start d) = k := (X.outgoing_iff k).mp (by rw [heq];simp)
  have hpe : W.point p = X.a (.inr e) := X.port_start W _ he
  have had : W.point a = X.a (.inr d) := X.port_start W _ hd
  have hpa : W.point p ≠ W.point a := fun h => hne (W.atPos.injective (Subtype.ext h))
  have hne' : X.a (.inr e) ≠ X.a (.inr d) := by rwa [← hpe,← had]
  have hx := X.activate W C.subcubic hp
  by_cases hh : ∃ v ∈ fiber k, v ≠ W.point p ∧ v ≠ W.point a ∧ X.Active k v
  · obtain ⟨v,hv,h₁,h₂,hh⟩ := hh
    exact X.ordered_center hk ho heq hne' hv (by rwa [← hpe]) (by rwa [← had]) hh
  push Not at hh
  have hs : W.Affordable p a 6 := by
    rcases ha with hc|hc|⟨t,h₁,h₂,ht⟩
    · exact W.close hne hc
    · exact W.chord_state hne hc
    exact (hh (W.point t) (W.atPos t).property (fun h => h₁ (W.atPos.injective (Subtype.ext h)))
      (fun h => h₂ (W.atPos.injective (Subtype.ext h))) (X.activate W C.subcubic ht)).elim
  have hc : (X.outs k).card = 2 := by
    rw [heq,card_pair (fun h => hne' (congrArg X.a h))]
  have hpay := X.gate_pay W ho (card_pos.mp (by omega)) hne hx hh hs
  rw [hc] at hpay
  convert hpay using 1
  norm_num

end Gap.Ear.Wiring
