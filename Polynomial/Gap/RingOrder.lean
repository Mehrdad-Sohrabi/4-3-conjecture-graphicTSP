import Gap.RingSources

/-! # Free sources off the outgoing sites -/
noncomputable section
namespace Gap.Ear.Wiring
open Finset Links Labelled Accounts Contraction Missing
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {C : Cover G} (X : Wiring C.packing G)
  {K A U : Finset C.Piece} {side : Edge C.packing G → Bool} {B : Finset (Edge C.packing G)}
  {prev : Requests C.Piece (Edge C.packing G)}

theorem free_open (k : C.Piece) (hf : X.Free k) (hk : ¬Contraction.Plain k) (hd : X.Down k)
    (hl : 1 ≤ (X.outs k).card) (hu : (X.outs k).card ≤ 2) :
    X.pay k (base k + 2 * ((X.outs k).card - 1 : ℕ)) := by
  have hs := C.subcubic
  let P := Missing.ports X.a X.b (fiber k)
  have mem (i) (hi : i ∈ fiber k) (e) (he : e ∈ P i) : e ∈ X.outs k := by
    obtain ⟨_,hx,hy⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨mem_univ _,hx.symm ▸ hi,hy⟩
  obtain ⟨e,he⟩ := card_pos.mp hl
  have ht := (mem_filter.mp he).2.1
  let R := (X.outs k).erase e
  have hr : R.card + 1 = (X.outs k).card := card_erase_add_one he
  obtain ⟨s,hsm,hsn,hdeg,hac⟩ := hf
  have hne : s ≠ X.a e := fun h => hsn (mem_image.mpr ⟨e,he,h.symm⟩)
  have hz : P s = ∅ := eq_empty_iff_forall_notMem.mpr (fun d hd =>
    hsn (mem_image.mpr ⟨d,mem _ hsm d hd,(mem_filter.mp hd).2.1⟩))
  let H := R.image X.a
  have hH : H ⊆ fiber k := by
    intro w hw
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hw
    exact (mem_filter.mp (mem_erase.mp hd).2).2.1
  have hwide (i) (hi : i ∈ fiber k) (hne' : i ≠ X.a e) :
      (P i).card ≤ 1 ∧ (i ∉ H → (X.insideAt k i).card + (P i).card ≤ 3) := by
    have hsub : P i ⊆ R := by
      intro d hh
      refine mem_erase.mpr ⟨?_,mem i hi _ hh⟩
      intro hd
      exact hne' (((mem_filter.mp hh).2.1).symm.trans (congrArg X.a hd))
    refine ⟨(card_le_card hsub).trans (by omega),?_⟩
    intro hm
    have heq : P i = ∅ := eq_empty_iff_forall_notMem.mpr (fun d hh =>
      hm ((mem_image.mpr ⟨d,hsub hh,(mem_filter.mp hh).2.1⟩)))
    rw [heq,card_empty,add_zero]
    exact X.small k hs _ hi
  have hlast : (P (X.a e)).card ≤ 2 := (card_le_card (mem _ ht)).trans hu
  have hfinal (hh : (P (X.a e)).card = 2) : X.a e ∈ H := by
    have hn : ¬ P (X.a e) ⊆ {e} := by
      intro he
      have := card_le_card he
      rw [card_singleton] at this
      omega
    obtain ⟨d,hd,hne⟩ := not_subset.mp hn
    exact (mem_image.mpr ⟨d,mem_erase.mpr
      ⟨mt mem_singleton.mpr hne,mem _ ht _ hd⟩,(mem_filter.mp hd).2.1⟩)
  have hx : Missing.ports X.a X.b (fiber k) (X.a e) ≠ ∅ := ne_empty_iff_nonempty.mpr
    ⟨e,mem_filter.mpr ⟨mem_univ _,rfl,(mem_filter.mp he).2.2⟩⟩
  have h := Accounts.sites X.physical hd (X.member k hs (three k hk))
    hsm ht hne hH (X.small k hs) hz (fun _ => ⟨hdeg,hac⟩) hwide hlast (fun hh => .inl (hfinal hh))
  simp only [ite_eq_right hx,card_empty,Nat.cast_zero,mul_zero,sub_zero] at h
  apply GateCan.mono h.gate
  have hle : H.card ≤ (X.outs k).card - 1 := by
    have hh : H.card ≤ R.card := card_image_le
    omega
  unfold base
  gcongr

def regularExits (k : C.Piece) :=
  (X.Separate k ∧ X.ThinPair k) ∨ ((∃ v ∈ fiber k, X.Together k v) ∧ X.Through k)

def orderCost (k : C.Piece) :=
  (if X.Free k then 0 else 1) + (if X.regularExits k then 0 else 1)

theorem order_rate (k : C.Piece) (hk : ¬Contraction.Plain k) (hd : X.Down k)
    (hl : 1 ≤ (X.outs k).card) (hu : (X.outs k).card ≤ 2) :
    X.pay k (base k + 2 * X.orderCost k) := by
  unfold orderCost
  by_cases hs : X.regularExits k
  · rw [ite_eq_left hs,add_zero]
    rcases hs with ⟨hi,e,he,hh⟩|⟨⟨v,hv,hp⟩,ht⟩
    · by_cases hf : X.Free k
      · simpa [hf] using X.free_at k hk hd hu hi hf he hh
      simpa [hf] using X.light k hk hd hu hi he hh
    by_cases hf : X.Free k
    · simpa [hf] using X.free_together hk hd hp hf ht hv
    simpa [hf] using X.together_light hk hd hp ht hv
  rw [ite_eq_right hs]
  by_cases hf : X.Free k
  · rw [ite_eq_left hf,zero_add]
    apply GateCan.mono (X.free_open k hf hk hd hl hu)
    gcongr
    omega
  rw [ite_eq_right hf]
  apply GateCan.mono (X.body_open k C.subcubic hk hd hl hu)
  gcongr

end Gap.Ear.Wiring
